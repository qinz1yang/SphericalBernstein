#pragma once
#include "cert_inputs.hpp"

namespace disk {
#ifndef DISK_DEGREE
#define DISK_DEGREE 12
#endif
constexpr int degree = DISK_DEGREE;
constexpr int count = (degree + 1) * (degree + 2) / 2;
inline int index(int total, int radial) { return total * (total + 1) / 2 + radial; }
inline mpz_class unit() { return mpz_class(1) << Box::bits; }
inline mpz_class up(const mpz_class& value) { return -((-value) >> Box::bits); }
inline Box radii[5][2];
struct Poly {
    std::array<mpz_class, count> coef{};
    mpz_class error = 0;
    int level = 0;
    Poly(long constant = 0) { coef[0] = mpz_class(constant) << Box::bits; }
    Poly(Box value) {
        coef[0] = (value.lo + value.hi) >> 1;
        error = value.hi - coef[0];
    }
    mpz_class norm() const {
        mpz_class result = error;
        for (const auto& entry : coef) result += abs(entry);
        return result;
    }
    Box val() const;
};
inline void set_linear(Poly& value,int axis,const mpz_class& numerator){value.coef[index(1,axis==0)]=numerator;}
inline Box constant_box(const Poly& value){return {value.coef[0],value.coef[0]};}
inline Poly shrink(Poly value, int level) {
    if (level < value.level || level > 4) throw std::logic_error("Invalid disk level");
    if (value.level == level) return value;
    for (int total = 1; total <= degree; ++total) {
        const int shift = 3 * (level - value.level) * total;
        mpz_class scale;
        mpz_ui_pow_ui(scale.get_mpz_t(), 7, (level - value.level) * total);
        for (int radial = 0; radial <= total; ++radial) {
            auto& entry = value.coef[index(total, radial)];
            if (entry == 0) continue;
            entry *= scale;
            if (!mpz_divisible_2exp_p(entry.get_mpz_t(), shift)) ++value.error;
            entry >>= shift;
        }
    }
    value.level = level;
    return value;
}
inline Box Poly::val() const {
    Poly final = shrink(*this, 4);
    const mpz_class radius = final.norm() - abs(final.coef[0]);
    return {final.coef[0] - radius, final.coef[0] + radius};
}
inline Poly operator-(Poly value) {
    for (auto& entry : value.coef) entry = -entry;
    return value;
}
inline Poly operator+(Poly left, Poly right) {
    const int level = std::max(left.level, right.level);
    left = shrink(std::move(left),level);
    right = shrink(std::move(right),level);
    for (int slot = 0; slot < count; ++slot) left.coef[slot] += right.coef[slot];
    left.error += right.error;
    return left;
}
inline Poly operator-(Poly left, const Poly& right) { return std::move(left) + (-right); }
inline Poly operator*(long scale, Poly value) {
    for (auto& entry : value.coef) entry *= scale;
    value.error *= std::abs(scale);
    return value;
}
inline Poly operator*(Poly left, Poly right) {
    Poly result;
    result.level = std::max(left.level, right.level);
    left = shrink(std::move(left),result.level);
    right = shrink(std::move(right),result.level);
    mpz_class loss = left.error * right.norm() + (left.norm() - left.error) * right.error;
    std::array<mpz_class, degree + 2> suffix{};
    for (int total = degree; total >= 0; --total) {
        suffix[total] = suffix[total+1];
        for (int col = 0; col <= total; ++col) suffix[total] += abs(right.coef[index(total,col)]);
    }
    for (int total = 0; total <= degree; ++total) for (int row = 0; row <= total; ++row) {
        const auto& first = left.coef[index(total,row)];
        if (first == 0) continue;
        loss += abs(first) * suffix[degree-total+1];
        for (int next = 0; next <= degree-total; ++next) for (int col = 0; col <= next; ++col) {
            const auto& second = right.coef[index(next,col)];
            mpz_addmul(result.coef[index(total+next,row+col)].get_mpz_t(),first.get_mpz_t(),second.get_mpz_t());
        }
    }
    result.error = up(loss);
    for (auto& entry : result.coef) {
        if (!mpz_divisible_2exp_p(entry.get_mpz_t(), Box::bits)) ++result.error;
        entry >>= Box::bits;
    }
    return result;
}
inline Poly sq(const Poly& value) { return value * value; }
inline Poly power(const Poly& value, int exponent) {
    if (exponent != -1 && exponent != -2) throw std::logic_error("Invalid exponent");
    Box constant(value.coef[0], value.coef[0]);
    Poly guess(Box(1) / (exponent == -1 ? root(constant) : constant));
    guess.error = 0;
    guess.level = value.level;
    for (int total = 1; total <= degree; ++total) for (int row = 0; row <= total; ++row) {
        mpz_class sum = 0;
        for (int next = 1; next <= total; ++next) {
            mpz_class part = 0;
            for (int col = std::max(0,next-total+row); col <= std::min(row,next); ++col)
                mpz_addmul(part.get_mpz_t(),value.coef[index(next,col)].get_mpz_t(),guess.coef[index(total-next,row-col)].get_mpz_t());
            sum += (exponent*next - 2*(total-next))*part;
        }
        guess.coef[index(total,row)] = sum/(2*total*value.coef[0]);
    }
    Poly defect = 1 - value * (exponent == -2 ? guess : sq(guess));
    mpz_class distance = defect.norm(), one = unit();
    if (distance >= one || (exponent == -1 && guess.coef[0] <= 0)) throw Unresolved{};
    guess.error = -Box::floor_div(-guess.norm()*distance,one-distance);
    return guess;
}
inline Poly operator/(const Poly& left, const Poly& right) { return left * power(right,-2); }
inline Poly derive(const Poly& value,int axis) {
    if(value.level >= 4) throw std::logic_error("Too many derivatives");
    Poly result;
    result.level = value.level;
    Box size = radii[value.level][axis];
    for(int total=0; total<degree; ++total) for(int row=0; row<=total; ++row){
        int next = row+(axis==0);
        mpz_class term = value.coef[index(total+1,next)] * (axis==0 ? next : total+1-next);
        Box enclosure = Box(term,term)/size;
        result.coef[index(total,row)] = enclosure.lo;
        result.error += enclosure.hi-enclosure.lo;
    }
    result = shrink(std::move(result),value.level+1);
    result.error += (Box(8*value.error,8*value.error)/size).hi;
    return result;
}
inline Poly ds(const Poly& value) { return derive(value,0); }
inline Poly dv(const Poly& value) { return derive(value,1); }
inline Poly trig_even(const Poly& value,int offset) {
    if(value.norm() > unit()) throw Unresolved{};
    mpz_class factorial=1;
    std::vector<Box> coefficients;
    for(int term=0;;++term){
        if(term) factorial *= (2*term+offset)*(2*term+offset-1);
        if(factorial > 4*unit()) break;
        coefficients.push_back(Box::rational(mpq_class(term%2?-1:1,factorial)));
    }
    Poly result;
    result.error=1;
    for(auto iter=coefficients.rbegin();iter!=coefficients.rend();++iter) result=result*value+Poly(*iter);
    return result;
}
template<class... Values> void tighten(Values&...) {}
}
