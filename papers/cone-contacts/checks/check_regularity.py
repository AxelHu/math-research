"""Independent numerical challenges for sections 13 and 14.

Use the standard library only. The counterexample checks retain the
current and adjacent transitions. The proof controls all remaining tails.
"""

from decimal import Decimal as D, localcontext


def power(x, reciprocal):
    if reciprocal == 1:
        return x
    if reciprocal == 2:
        return x.sqrt()
    raise ValueError("This check uses only powers 1 and 1/2.")


def transition(x, h, rec):
    """Return P_h and its first derivative."""
    r = 1 + D(1) / rec
    if x <= 0:
        return D(0), D(0)
    active = min(x, h)
    slope = power(active, rec)
    return slope * (active / r + x - active), slope


def data(rec, m, d, n, k, marks, x, y, mixed=True, correction=True):
    r = 1 + D(1) / rec
    pos, neg = max(x, D(0)), max(-x, D(0))
    z = max(pos ** m + y, D(0))
    w, ay, ax = power(z, rec), power(abs(y), rec), power(neg, rec)
    f = (z * w + abs(y) * ay + n * neg * ax) / r
    fx = m * pos ** (m - 1) * w - n * ax
    fy = w + (ay if y >= 0 else -ay)
    for a in marks:
        h = a ** m
        value, slope = transition(x - a, h, rec)
        f += n * value
        fx += n * slope
        if mixed:
            value, slope = transition(x + y - a, h, rec)
            f += value
            fx += slope
            fy += slope
        if correction:
            value, slope = transition(-y - d * h, h, rec)
            f += k * value
            fy -= k * slope
    return f, fx, fy


def check_dimension_three(rec, m, initial):
    # Constants selected in the order specified by the proof.
    d = D(2) ** (-2 * rec * (6 + 3 * rec))
    alpha = D(1) / rec
    n = 2 * power(200 / d, rec)
    k = 3 * n
    assert power(1 - 2 * d, rec) - power(2 * d, rec) >= D("0.5")
    assert 8 * power(d, rec).sqrt() < D("0.5") * D(6) ** (-rec)
    assert (2 / n) ** rec < d / 100 and (6 / k) ** rec < d / 100
    s = initial ** 40
    marks = [initial, s, s ** 40]
    h = s ** m
    c = power(h, rec)
    eta = h / s
    assert power(marks[-1] ** m, rec) < c * eta ** (rec + 2)
    base = h * c / (1 + alpha)
    scale = h * c * eta ** (1 + rec)
    limit = c * (1 + eta)
    params = (rec, m, d, n, k, marks)

    def check_point(x, y, **flags):
        value, gx, gy = data(*params, x, y, **flags)
        norm2 = gx * gx + gy * gy
        intercept = gx * x + gy * y - value
        return value, norm2, norm2 + intercept * intercept

    f, _, tilt2 = check_point(s, D(0))
    assert base <= f < base + scale
    assert tilt2 <= (c * (1 + (m * m + 2) * eta * eta)) ** 2

    # Include both sides of the activated x and y transitions, the old
    # side x<s, and an independently tilted negative-x branch.
    xs = [s * j / 10 for j in range(11)]
    xs += [-h * (D(j) / (10 * n)) ** rec for j in range(1, 12)]
    xs += [s + h * (eta * j / 10) ** rec for j in range(1, 21)]
    xs += [s + h * (D(j) / (10 * n)) ** rec for j in range(1, 12)]
    ys = [d * j / 10 for j in range(11)]
    ys += [d + (D(j) / (10 * k)) ** rec for j in range(1, 21)]
    ys += [(eta * j / 10) ** rec for j in range(1, 16)]
    ys += [eta ** (1 + rec), D(1), 1 + eta / 4]
    worst = D(0)
    hits = 0
    total = 0
    for x in xs:
        for y in ys:
            value, grad2, cost2 = check_point(x, -h * y)
            total += 1
            if grad2 <= limit * limit:
                ratio = (value - base) / scale
                assert ratio < 100 * n
                worst = max(worst, ratio)
                if ratio > 1 and cost2 <= limit * limit:
                    hits += 1
    assert hits > 0

    # Negative controls. Removing either correction produces admissible
    # contacts much higher than the claimed size on the full example.
    without_y = check_point(s, -h * (1 + eta / 4), correction=False)
    step = (eta.sqrt() / (2 * n)) ** rec
    without_xy = check_point(s + h * step, D(0), mixed=False)
    for value, _, cost2 in [without_y, without_xy]:
        assert cost2 < limit * limit
        assert (value - base) / scale > 1000 * n
    return total, hits, worst / n


def check_planar_increments():
    count = 0
    for rec in (1, 2, 3, 4):
        alpha = D(1) / rec
        previous = []
        for j in range(1, 81):
            t = D(j) / 1024
            x = t ** rec
            f = t * x / (1 + alpha)
            intercept = t * x - f
            line = (t * t + intercept * intercept).sqrt()
            plane = line / (1 + line * line).sqrt()
            for z, y in [(f, line), (f, plane)]:
                assert z >= y ** (rec + 1) / 8
            for old, u, v in previous:
                assert f - old >= line * (line - u) ** rec / 8
                assert f - old >= plane * (plane - v) ** rec / 8
                count += 2
            previous.append((f, line, plane))
    print(f"{count} low-dimensional increment comparisons passed.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    with localcontext() as ctx:
        ctx.prec = 680
        check_planar_increments()
        total = hits = 0
        worst = D(0)
        for rec in (1, 2):
            for m in (2, 3):
                for initial in (D("0.1"), D("0.01")):
                    size, matching, ratio = check_dimension_three(rec, m, initial)
                    total += size
                    hits += matching
                    worst = max(worst, ratio)
        print(f"{total} three-dimensional points checked, {hits} positive matching tests.")
        print(f"Maximum normalized excess / N was {worst:.6g}.")
        print("All 16 deletion controls exceeded 1000 N at admissible cost.")
