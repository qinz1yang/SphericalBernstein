#pragma once

#include <algorithm>
#include <array>
#include <gmpxx.h>
#include <stdexcept>

struct Unresolved {};
// A computed enclosure that does not establish the checked inequality or calibration (exit status 2).
struct NotEstablished : std::runtime_error { using std::runtime_error::runtime_error; };

struct Interval {
    static inline unsigned bits = 160;
    mpz_class lo, hi;

    Interval(long value = 0) : lo(mpz_class(value) << bits), hi(lo) {}
    Interval(mpz_class lower, mpz_class upper) : lo(std::move(lower)), hi(std::move(upper)) {}

    static mpz_class floor_shift(const mpz_class& value) { return value >> bits; }
    static mpz_class ceil_shift(const mpz_class& value) { return -floor_shift(-value); }
    static mpz_class floor_div(const mpz_class& num, const mpz_class& den) {
        mpz_class out;
        mpz_fdiv_q(out.get_mpz_t(), num.get_mpz_t(), den.get_mpz_t());
        return out;
    }
    static Interval rational(const mpq_class& value) {
        const mpz_class numerator = value.get_num() << bits;
        return {floor_div(numerator, value.get_den()), -floor_div(-numerator, value.get_den())};
    }
    static Interval hull(const Interval& left, const Interval& right) { return {std::min(left.lo, right.lo), std::max(left.hi, right.hi)}; }
    static Interval intersect(const Interval& left, const Interval& right) {
        Interval result{std::max(left.lo, right.lo), std::min(left.hi, right.hi)};
        if (result.lo > result.hi) throw NotEstablished("Disjoint enclosures");
        return result;
    }
    friend Interval operator-(const Interval& value) { return {-value.hi, -value.lo}; }
    friend Interval operator+(const Interval& left, const Interval& right) {
        return {left.lo + right.lo, left.hi + right.hi};
    }
    friend Interval operator-(const Interval& left, const Interval& right) { return left + -right; }
    friend Interval operator*(const Interval& left, const Interval& right) {
        if (left.lo >= 0 && right.lo >= 0)
            return {floor_shift(left.lo * right.lo), ceil_shift(left.hi * right.hi)};
        const std::array<mpz_class, 4> products{left.lo * right.lo, left.lo * right.hi,
                                              left.hi * right.lo, left.hi * right.hi};
        const auto extrema = std::minmax_element(products.begin(), products.end());
        return {floor_shift(*extrema.first), ceil_shift(*extrema.second)};
    }
    friend Interval operator*(long factor, const Interval& value) {
        if (factor < 0) return -((-factor) * value);
        return {factor * value.lo, factor * value.hi};
    }
    friend Interval operator/(const Interval& num, const Interval& den) {
        if (den.lo <= 0 && den.hi >= 0) throw Unresolved{};
        if (den.hi < 0) return (-num) / (-den);
        const mpz_class lowden = num.lo < 0 ? den.lo : den.hi;
        const mpz_class highden = num.hi > 0 ? den.lo : den.hi;
        return {floor_div(num.lo << bits, lowden), -floor_div((-num.hi) << bits, highden)};
    }
    friend Interval square(const Interval& value) {
        const mpz_class lower = value.lo * value.lo, upper = value.hi * value.hi;
        return {value.lo <= 0 && value.hi >= 0 ? mpz_class(0) : floor_shift(std::min(lower, upper)),
                ceil_shift(std::max(lower, upper))};
    }
    friend Interval root(const Interval& value) {
        if (value.lo < 0) throw Unresolved{};
        const mpz_class lower = value.lo << bits, upper = value.hi << bits;
        mpz_class lowroot, highroot;
        mpz_sqrt(lowroot.get_mpz_t(), lower.get_mpz_t());
        mpz_sqrt(highroot.get_mpz_t(), upper.get_mpz_t());
        if (highroot * highroot != upper) ++highroot;
        return {lowroot, highroot};
    }
    mpz_class abs_upper() const { return std::max(mpz_class(-lo), hi); }
    mpz_class abs_lower() const { return std::max({mpz_class(0), lo, mpz_class(-hi)}); }
};

struct Differential {
    Interval value, ds, dv;

    Differential(long constant = 0) : value(constant) {}
    Differential(Interval v, Interval s = 0, Interval angle = 0)
        : value(std::move(v)), ds(std::move(s)), dv(std::move(angle)) {}

    friend Differential operator+(const Differential& left, const Differential& right) {
        return {left.value + right.value, left.ds + right.ds, left.dv + right.dv};
    }
    friend Differential operator-(const Differential& left, const Differential& right) {
        return {left.value - right.value, left.ds - right.ds, left.dv - right.dv};
    }
    friend Differential operator*(const Differential& left, const Differential& right) {
        return {left.value * right.value, left.ds * right.value + left.value * right.ds,
                left.dv * right.value + left.value * right.dv};
    }
    friend Differential operator*(long factor, const Differential& value) {
        return {factor * value.value, factor * value.ds, factor * value.dv};
    }
    friend Differential operator/(const Differential& num, const Differential& den) {
        const Interval quotient = num.value / den.value;
        return {quotient, (num.ds - quotient * den.ds) / den.value,
                (num.dv - quotient * den.dv) / den.value};
    }
    friend Differential square(const Differential& input) {
        return {square(input.value), 2 * input.value * input.ds, 2 * input.value * input.dv};
    }
    friend Differential root(const Differential& input) {
        const Interval result = root(input.value);
        return {result, input.ds / (2 * result), input.dv / (2 * result)};
    }
};
