"""How long the soft rule holds back independent bits (notes/two-rates.md, Section 8).

A resource opens b independent bits once. In each stay the robot releases it or holds it back, with
chances proportional to 2^(beta L), that is to loss^(-s) with s = beta/eta. It foresees its own
later choices (backward induction over many stays). With a = exp(-zeta*omega_H*d) and
g = exp(-omega_r*d) the count after a release is V = 1 + a 2^b W, where W is the count without the
bits. While the resource is closed, a trajectory with a release of chance p counts with p^zeta.

The script prints the mean number of stays until the release, and compares it with 2^(k b),
k = beta/(zeta (1 + beta)), the growth derived by hand for the case that no quick release is stable:
s > 1 and g^s (s - 1)^(s - 1)/s^s < 1 - g. Needs no packages, runs for some seconds.
"""
from math import exp, log


def mean_wait(b, a, g, zeta, eta, s, stays):
    """Mean number of stays until the release, and the last chance of a release."""
    th, X = eta / zeta, 2.0 ** b
    W = M = Vc = Lc = 1.0  # the last moment: count 1, loss 1, released or not
    wait = p = 0.0
    for _ in range(stays):
        Vr, Vh = 1 + a * X * W, 1 + a * Vc
        Lr, Lh = Vr ** -th + g * M, Vh ** -th + g * Lc
        odds = s * (log(Lr) - log(Lh))  # of holding back, as a logarithm
        h = 1 / (1 + exp(-odds)) if odds > -700 else 0.0
        p = exp(-odds) / (1 + exp(-odds)) if odds > 0 else 1 - h
        Vc, Lc = p ** zeta * Vr + h ** zeta * Vh, p * Lr + h * Lh
        wait = h * (1 + wait)
        W = 1 + a * W
        M = W ** -th + g * M
    return wait, p


def main():
    zeta = eta = 2.0
    bits = (4, 8, 12, 16)
    print("zeta = eta = 2, both rates 1 %% a year; mean wait in stays for %s bits" % (bits,))
    for d in (20, 5, 1):
        a, g = exp(-zeta * .01 * d), exp(-.01 * d)
        for s in (.5, .9, 1.5, 3, 10):
            waits = [mean_wait(b, a, g, zeta, eta, s, 40000)[0] for b in bits]
            slow = s > 1 and g ** s * (s - 1) ** (s - 1) / s ** s < 1 - g
            beta = s * eta
            note = ""
            if slow:
                growth = log(waits[-1] / waits[-2], 2) / (bits[-1] - bits[-2])
                note = "  growth per bit: %.3f, by hand %.3f" % (growth, beta / (zeta * (1 + beta)))
            print("  stay %2d years, beta/eta = %-4g %s%s" % (
                d, s, " ".join("%9.2f" % w for w in waits), note))


if __name__ == "__main__":
    main()
