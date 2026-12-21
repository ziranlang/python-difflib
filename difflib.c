#include "../python/py_common.h"
#include "../python/py_text.h"
#include <zx.h>

static void append(Value rows, Value item) {
  zx_set(rows, zx_length(rows), item);
}

static int at(Value row, int i) {
  return (int)zx_number(zx_get(row, i));
}

/* The object key of a sequence element. Elements that a Python dict treats as
 * one key share it: True, 1 and 1.0 alike, and 0.0 with -0.0. Each tuple item
 * key carries its length, so different tuples never share a key. */
static Value key(Value item) {
  if (zxv_is_string(item)) {
    return zx_join("s:", item);
  }
  if (py_is_real(item)) {
    double x = zx_number(item);
    return zx_join("n:", py_number_repr(zx(x == floor(x) ? x + 0.0 : x)));
  }
  if (py_absent(item)) {
    return zx("none");
  }
  if (zxv_is_array(item)) {
    Value parts = zx_list("t:");
    for (int i = 0; i < zx_length(item); i++) {
      Value part = key(zx_get(item, i));
      zxv_append(parts, py_number_repr(zx(zx_length(part))));
      zxv_append(parts, zx(":"));
      zxv_append(parts, part);
    }
    return zxv_join_items(parts, zx(""));
  }
  py_throw_val("TypeError",
               zx_join("unsupported sequence element type: ", py_type_name(item)));
  return zx_undefined();
}

static void set_b(Value state, Value sequence) {
  Value b = py_to_array(sequence), positions = zx_object(), junk = zx_object();
  Value isjunk = zx_get(state, "isjunk");
  for (int j = 0; j < zx_length(b); j++) {
    Value item = zx_get(b, j), k = key(item), list = zx_get(positions, k);
    if (py_absent(list)) {
      list = zx_array();
      zx_set(positions, k, list);
      if (!py_absent(isjunk) && zx_truth(zx_call(isjunk, item))) {
        zx_set(junk, k, 1);
      }
    }
    append(list, zx(j));
  }
  zx_set(state, "b", b);
  zx_set(state, "positions", positions);
  zx_set(state, "junk", junk);
  zx_set(state, "blocks", zx_null());
  zx_set(state, "codes", zx_null());
}

static Value match(int i, int j, int n) {
  Value m = py_tuple_from_array(zx_list(i, j, n));
  zx_set(m, "a", i);
  zx_set(m, "b", j);
  zx_set(m, "size", n);
  return m;
}

/* Each row stores the lengths of equal suffixes ending at the indexed
 * positions in b. Strict improvement preserves the earliest i, then j. */
static Value longest(Value state, int lo, int hi, int left, int right) {
  Value a = zx_get(state, "a"), b = zx_get(state, "b"),
        positions = zx_get(state, "positions");
  Value junk = zx_get(state, "junk"), previous = zx_object();
  int popular = zx_truth(zx_get(state, "autojunk")) && zx_length(b) >= 200;
  int x = lo, y = left, n = 0;
  for (int i = lo; i < hi; i++) {
    Value k = key(zx_get(a, i)), list = zx_get(positions, k), row = zx_object();
    if (!py_absent(list) && !zx_truth(zx_get(junk, k)) &&
        !(popular && zx_length(list) > (int)zx_length(b) / 100 + 1)) {
      for (int p = 0; p < zx_length(list); p++) {
        int j = at(list, p);
        if (j < left) {
          continue;
        }
        if (j >= right) {
          break;
        }
        Value prev = zx_get(previous, j - 1);
        int length = py_absent(prev) ? 1 : 1 + (int)zx_number(prev);
        zx_set(row, j, length);
        if (length > n) {
          n = length;
          x = i + 1 - n;
          y = j + 1 - n;
        }
      }
    }
    previous = row;
  }
  /* Popular elements may extend a match. Junk can only be included after
   * the non-junk interval has been expanded in both directions. */
  for (int pass = 0; pass < 2; pass++) {
    while (x > lo && y > left && zx_equal(zx_get(a, x - 1), zx_get(b, y - 1)) &&
           !!zx_truth(zx_get(junk, key(zx_get(b, y - 1)))) == pass) {
      x--;
      y--;
      n++;
    }
    while (x + n < hi && y + n < right &&
           zx_equal(zx_get(a, x + n), zx_get(b, y + n)) &&
           !!zx_truth(zx_get(junk, key(zx_get(b, y + n)))) == pass) {
      n++;
    }
  }
  return match(x, y, n);
}

static Value blocks(Value state) {
  Value result = zx_get(state, "blocks");
  if (!py_absent(result)) {
    return result;
  }
  int na = (int)zx_length(zx_get(state, "a")), nb = (int)zx_length(zx_get(state, "b"));
  Value stack = zx_list(zx_list(0, na, 0, nb));
  result = zx_array();
  /* Stack entries are either a four-bound search interval or a finished
   * match. Visit the left interval first so adjacent runs can be coalesced. */
  while (zx_length(stack)) {
    Value range = py_list_pop(stack);
    if (zx_length(range) == 3) {
      int last = (int)zx_length(result) - 1;
      if (last >= 0) {
        Value prev = zx_get(result, last);
        if (at(prev, 0) + at(prev, 2) == at(range, 0) &&
            at(prev, 1) + at(prev, 2) == at(range, 1)) {
          zx_set(result, last,
                 match(at(prev, 0), at(prev, 1), at(prev, 2) + at(range, 2)));
          continue;
        }
      }
      append(result, range);
      continue;
    }
    int lo = at(range, 0), hi = at(range, 1), left = at(range, 2), right = at(range, 3);
    Value m = longest(state, lo, hi, left, right);
    int x = at(m, 0), y = at(m, 1), n = at(m, 2);
    if (!n) {
      continue;
    }
    if (x + n < hi && y + n < right) {
      append(stack, zx_list(x + n, hi, y + n, right));
    }
    append(stack, m);
    if (lo < x && left < y) {
      append(stack, zx_list(lo, x, left, y));
    }
  }
  append(result, match(na, nb, 0));
  zx_set(state, "blocks", result);
  return result;
}

static void no_arguments(Value args) {
  Value kw;
  if (py_split_args(args, &kw) || !py_absent(kw)) {
    py_throw("TypeError", "expected no arguments");
  }
}

static Value matching_blocks(Value state, Value args) {
  no_arguments(args);
  return blocks(state);
}

static Value opcodes(Value state, Value args) {
  no_arguments(args);
  Value cached = zx_get(state, "codes");
  if (!py_absent(cached)) {
    return cached;
  }
  Value matches = blocks(state), out = zx_array();
  int i = 0, j = 0;
  for (int k = 0; k < zx_length(matches); k++) {
    Value m = zx_get(matches, k);
    int x = at(m, 0), y = at(m, 1), length = at(m, 2);
    if (i < x || j < y) {
      const char *tag = i == x ? "insert" : j == y ? "delete" : "replace";
      append(out, py_tuple_from_array(zx_list(tag, i, x, j, y)));
    }
    i = x + length;
    j = y + length;
    if (length) {
      append(out, py_tuple_from_array(zx_list("equal", x, i, y, j)));
    }
  }
  zx_set(state, "codes", out);
  return out;
}

/* CPython shortens the cached first and last equal runs when the group
 * iterator starts. Subsequent get_opcodes calls observe those same bounds. */
static void trim_context(Value codes, int n) {
  if (!zx_length(codes)) {
    return;
  }
  for (int side = 0; side < 2; side++) {
    int i = side ? (int)zx_length(codes) - 1 : 0;
    Value code = zx_get(codes, i);
    if (!zx_equal(zx_get(code, 0), "equal")) {
      continue;
    }
    int a = at(code, 1), b = at(code, 2), c = at(code, 3), d = at(code, 4);
    if (b - a <= n) {
      continue;
    }
    if (side) {
      b = a + n;
      d = c + n;
    } else {
      a = b - n;
      c = d - n;
    }
    zx_set(codes, i, py_tuple_from_array(zx_list("equal", a, b, c, d)));
  }
}

/* Split long unchanged runs into trailing and leading context. Retain the
 * remaining half in the iterator until the next group is requested. */
static Value next_group(Value it, Value args) {
  (void)args;
  Value codes = zx_get(it, "codes"), group = zx_array(),
        pending = zx_get(it, "pending");
  int n = (int)zx_number(zx_get(it, "context"));
  if (py_absent(codes)) {
    codes = opcodes(zx_get(it, "matcher"), zx_array());
    trim_context(codes, n);
    zx_set(it, "codes", codes);
  }
  if (!py_absent(pending)) {
    append(group, pending);
    zx_set(it, "pending", zx_null());
  }
  int i = (int)zx_number(zx_get(it, "cursor"));
  int changed = 0;
  while (i < zx_length(codes)) {
    Value code = zx_get(codes, i++);
    if (!zx_equal(zx_get(code, 0), "equal")) {
      append(group, code);
      changed = 1;
      continue;
    }
    int a = at(code, 1), b = at(code, 2), c = at(code, 3), d = at(code, 4);
    if (b - a > 2 * n) {
      zx_set(it, "pending", py_tuple_from_array(zx_list("equal", b - n, b, d - n, d)));
      append(group, py_tuple_from_array(zx_list("equal", a, a + n, c, c + n)));
      break;
    }
    append(group, code);
  }
  zx_set(it, "cursor", i);
  return changed ? zx_props("done", zx_bool(0), "value", group)
                 : zx_props("done", zx_bool(1));
}

static Value grouped(Value state, Value args) {
  Value kw;
  size_t count = py_split_args(args, &kw);
  const char *names[] = {"n"};
  py_validate_keywords(kw, count, names, 1);
  if (count > 1) {
    py_throw("TypeError", "expected one context size");
  }
  Value n = py_arg(args, count, 0, kw, "n", zx(3));
  if (!zxv_is_number(n)) {
    py_throw("TypeError", "expected a context size");
  }
  double context = zx_number(n);
  if (!(context >= 0)) {
    py_throw("ValueError", "expected nonnegative context");
  }
  Value it = zx_props("matcher", state, "cursor", 0, "context",
                      context > 1073741823 ? 1073741823 : (int)context);
  return zx_props("next", zxv_bind(next_group, it));
}

static double score(Value state, int mode) {
  Value a = zx_get(state, "a"), b = zx_get(state, "b");
  int na = (int)zx_length(a), nb = (int)zx_length(b), total = 0;
  if (!na && !nb) {
    return 1.0;
  }
  if (mode == 2) {
    total = na < nb ? na : nb;
  } else if (mode == 1) {
    Value used = zx_object(), positions = zx_get(state, "positions");
    for (int i = 0; i < na; i++) {
      Value k = key(zx_get(a, i)), list = zx_get(positions, k), v = zx_get(used, k);
      int count = py_absent(v) ? 0 : (int)zx_number(v);
      if (!py_absent(list) && count < zx_length(list)) {
        total++;
        zx_set(used, k, count + 1);
      }
    }
  } else {
    Value matches = blocks(state);
    for (int i = 0; i < zx_length(matches); i++) {
      total += at(zx_get(matches, i), 2);
    }
  }
  return 2.0 * total / (na + nb);
}

static Value ratio(Value state, Value args) {
  no_arguments(args);
  return zx(score(state, 0));
}

static Value quick(Value state, Value args) {
  no_arguments(args);
  return zx(score(state, 1));
}

static Value real_quick(Value state, Value args) {
  no_arguments(args);
  return zx(score(state, 2));
}

static Value find_match(Value state, Value args) {
  Value kw;
  size_t n = py_split_args(args, &kw);
  const char *names[] = {"alo", "ahi", "blo", "bhi"};
  py_validate_keywords(kw, n, names, 4);
  if (n > 4) {
    py_throw("TypeError", "expected at most four bounds");
  }
  int bounds[4];
  for (int i = 0; i < 4; i++) {
    Value v = py_arg(args, n, i, kw, names[i], zx_null());
    int limit = (int)zx_length(zx_get(state, i < 2 ? "a" : "b"));
    if (py_absent(v)) {
      bounds[i] = i % 2 ? limit : 0;
    } else if (!zxv_is_number(v)) {
      py_throw("TypeError", "expected integer index");
    } else if (zx_number(v) < 0 || zx_number(v) > limit) {
      py_throw("IndexError", "sequence index out of range");
    } else {
      bounds[i] = (int)zx_number(v);
    }
  }
  return longest(state, bounds[0], bounds[1], bounds[2], bounds[3]);
}

static void set_a(Value state, Value sequence) {
  zx_set(state, "a", py_to_array(sequence));
  zx_set(state, "blocks", zx_null());
  zx_set(state, "codes", zx_null());
}

static Value change(Value context, Value args) {
  Value kw, state = zx_get(context, 0);
  int which = at(context, 1);
  const char *names[] = {which == 2 ? "b" : "a", "b"};
  size_t n = py_split_args(args, &kw), count = which ? 1 : 2;
  py_validate_keywords(kw, n, names, count);
  if (n > count) {
    py_throw("TypeError", "too many arguments");
  }
  Value first = py_require_arg(args, n, 0, kw, names[0]);
  if (!which) {
    Value second = py_require_arg(args, n, 1, kw, "b");
    set_a(state, first);
    set_b(state, second);
  } else if (which == 1) {
    set_a(state, first);
  } else {
    set_b(state, first);
  }
  return zx_null();
}

static Value matcher(Value context, Value args) {
  (void)context;
  Value kw;
  size_t n = py_split_args(args, &kw);
  const char *names[] = {"isjunk", "a", "b", "autojunk"};
  py_validate_keywords(kw, n, names, 4);
  if (n > 4) {
    py_throw("TypeError", "expected at most four arguments");
  }
  Value state = zx_props("isjunk", py_arg(args, n, 0, kw, "isjunk", zx_null()),
                         "autojunk", py_arg(args, n, 3, kw, "autojunk", zx_bool(1)));
  set_a(state, py_arg(args, n, 1, kw, "a", zx("")));
  set_b(state, py_arg(args, n, 2, kw, "b", zx("")));
  return zx_props(
      "find_longest_match", zxv_bind(find_match, state), "get_matching_blocks",
      zxv_bind(matching_blocks, state), "get_opcodes", zxv_bind(opcodes, state),
      "get_grouped_opcodes", zxv_bind(grouped, state), "ratio", zxv_bind(ratio, state),
      "quick_ratio", zxv_bind(quick, state), "real_quick_ratio",
      zxv_bind(real_quick, state), "set_seqs", zxv_bind(change, zx_list(state, 0)),
      "set_seq1", zxv_bind(change, zx_list(state, 1)), "set_seq2",
      zxv_bind(change, zx_list(state, 2)));
}

/* Compare equal-score candidates in Unicode code point order, including
 * supplementary characters whose first UTF-16 unit sorts before U+E000. */
static int greater(Value a, Value b) {
  if (!zxv_is_string(a) || !zxv_is_string(b)) {
    return !zxv_less_equal(a, b);
  }
  int i = 0;
  while (i < zx_length(a) && i < zx_length(b)) {
    int x = (int)zx_char_code(a, i), y = (int)zx_char_code(b, i);
    if (x != y) {
      if (x >= 0xd800 && x < 0xdc00 && y >= 0xe000) {
        return 1;
      }
      if (y >= 0xd800 && y < 0xdc00 && x >= 0xe000) {
        return 0;
      }
      return x > y;
    }
    i++;
  }
  return zx_length(a) > zx_length(b);
}

static Value close_matches(Value context, Value args) {
  (void)context;
  Value kw;
  size_t n = py_split_args(args, &kw);
  const char *names[] = {"word", "possibilities", "n", "cutoff"};
  py_validate_keywords(kw, n, names, 4);
  if (n > 4) {
    py_throw("TypeError", "expected at most four arguments");
  }
  Value word = py_require_arg(args, n, 0, kw, "word"),
        candidates = py_require_arg(args, n, 1, kw, "possibilities");
  Value count = py_arg(args, n, 2, kw, "n", zx(3)),
        threshold = py_arg(args, n, 3, kw, "cutoff", zx(0.6));
  if (!zxv_is_number(count) || !py_is_real(threshold)) {
    py_throw("TypeError", "expected numeric limits");
  }
  double limit = zx_number(count), cutoff = zx_number(threshold);
  if (!(limit > 0)) {
    zxv_throw(zx_props("kind", "ValueError", "message",
                       zx_join("n must be > 0: ", py_number_repr(count))));
  }
  if (!(cutoff >= 0 && cutoff <= 1)) {
    zxv_throw(
        zx_props("kind", "ValueError", "message",
                 zx_join("cutoff must be in [0.0, 1.0]: ", py_number_repr(threshold))));
  }
  if (floor(limit) != limit) {
    py_throw("TypeError", "n must be an integer");
  }
  Value state = zx_props("isjunk", zx_null(), "autojunk", zx_bool(1));
  set_b(state, word);
  Value choices = py_to_array(candidates), words = zx_array(), scores = zx_array();
  for (int i = 0; i < zx_length(choices); i++) {
    Value candidate = zx_get(choices, i);
    set_a(state, candidate);
    if (score(state, 2) < cutoff || score(state, 1) < cutoff) {
      continue;
    }
    double value = score(state, 0);
    if (value < cutoff) {
      continue;
    }
    int j = (int)zx_length(words);
    while (j > 0) {
      double prev = zx_number(zx_get(scores, j - 1));
      Value other = zx_get(words, j - 1);
      if (prev > value || (prev == value && !greater(candidate, other))) {
        break;
      }
      if (j < limit) {
        zx_set(words, j, other);
        zx_set(scores, j, prev);
      }
      j--;
    }
    if (j < limit) {
      zx_set(words, j, candidate);
      zx_set(scores, j, value);
    }
  }
  return words;
}

static void zx_module_init(void) {
  zxv_export("get_close_matches", zxv_bind(close_matches, zx_null()));
  zxv_export("SequenceMatcher", zxv_bind(matcher, zx_null()));
}
