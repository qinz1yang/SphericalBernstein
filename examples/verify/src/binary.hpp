#pragma once
#include "axial.hpp"
#include "coefficients.hpp"
#include <cfenv>
#include <cfloat>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <limits>

static_assert(std::numeric_limits<double>::is_iec559 &&
              std::numeric_limits<double>::digits == 53 &&
              std::numeric_limits<double>::max_exponent == 1024);
#if !defined(FLT_EVAL_METHOD) || FLT_EVAL_METHOD != 0
#error "binary64 operations must be evaluated in binary64"
#endif
#ifndef FE_DOWNWARD
#error "FE_DOWNWARD is required"
#endif

// One IEEE 754 binary64 operation each, rounded in the dynamic rounding mode, which rounding()
// sets to FE_DOWNWARD. The operands are read through volatile objects, so the compiler can
// neither evaluate the operation at translation time nor move it ahead of the mode change.
inline double add_down(double left,double right) {volatile double a=left,b=right; return a+b;}
inline double mul_down(double left,double right) {volatile double a=left,b=right; return a*b;}
inline double div_down(double left,double right) {volatile double a=left,b=right; return a/b;}
inline double sqrt_down(double value) {volatile double a=value; return std::sqrt(a);}

struct Binary {
    double lo, hi;
    Binary(double value=0) : lo(value),hi(value) {}
    Binary(double low,double high) : lo(low),hi(high) {}
    explicit Binary(const Interval& value) :
        lo(std::nextafter(std::ldexp(value.lo.get_d(),-int(Interval::bits)),-INFINITY)),
        hi(std::nextafter(std::ldexp(value.hi.get_d(),-int(Interval::bits)),INFINITY)) {
        if (!std::isfinite(lo) || !std::isfinite(hi)) throw Unresolved{};
        if (value.lo==0) lo=0;
        if (value.hi==0) hi=0;
    }
    friend Binary operator-(Binary value) {return {-value.hi,-value.lo};}
    friend Binary operator+(Binary left,Binary right) {return {add_down(left.lo,right.lo),-add_down(-left.hi,-right.hi)};}
    friend Binary operator-(Binary left,Binary right) {return left+(-right);}
    friend Binary operator*(Binary left,Binary right) {
        if(left.lo>=0) {
            if(right.lo>=0) return {mul_down(left.lo,right.lo),-mul_down(-left.hi,right.hi)};
            if(right.hi<=0) return {mul_down(left.hi,right.lo),-mul_down(-left.lo,right.hi)};
            return {mul_down(left.hi,right.lo),-mul_down(-left.hi,right.hi)};
        }
        if(left.hi<=0) return (-left)*(-right);
        if(right.lo>=0 || right.hi<=0) return right*left;
        return {std::min(mul_down(left.lo,right.hi),mul_down(left.hi,right.lo)),-std::min(mul_down(-left.lo,right.lo),mul_down(-left.hi,right.hi))};
    }
    friend Binary operator/(Binary left,Binary right) {
        if(right.lo<=0) throw Unresolved{};
        return left*Binary(div_down(1,right.hi),-div_down(-1,right.lo));
    }
    friend Binary square(Binary value) {
        if (value.hi<=0) value=-value;
        double high=std::max(-value.lo,value.hi);
        return {value.lo<=0 ? 0 : mul_down(value.lo,value.lo),-mul_down(-high,high)};
    }
    friend Binary root(Binary value) {
        if(value.lo<0) throw Unresolved{};
        return {sqrt_down(value.lo),std::nextafter(sqrt_down(value.hi),INFINITY)};
    }
};

[[noreturn]] inline void rounding_failure(const char* check) {
    std::fprintf(stderr,"binary64 downward rounding self-test failed: %s\n",check);
    std::abort();
}
// Sets FE_DOWNWARD and tests it on the operations above. Each signed case has an exact
// result strictly between two binary64 numbers where the downward and nearest results
// differ; the two signs also exclude rounding toward zero and upward. The last cases
// require gradual underflow: no flush to zero of results, no zeroing of subnormal inputs,
// and downward rounding below the normal range. Results are compared bit for bit, so a
// comparison that treats subnormal numbers as zero cannot hide a flushed result.
inline void rounding() {
    if(std::fesetround(FE_DOWNWARD)!=0 || std::fegetround()!=FE_DOWNWARD) rounding_failure("fesetround");
    struct Case {const char* name; double result,expected;};
    const Case cases[]={
        {"add positive",add_down(1,-0x1p-60),0x1.fffffffffffffp-1},
        {"add negative",add_down(-1,-0x1p-60),-0x1.0000000000001p+0},
        {"multiply positive",mul_down(0x1.0000002p+27,0x1.0000006p+27),0x1.0000008p+54},
        {"multiply negative",mul_down(-0x1.0000002p+27,0x1.0000002p+27),-0x1.0000004000001p+54},
        {"divide positive",div_down(1,10),0x1.9999999999999p-4},
        {"divide negative",div_down(-1,3),-0x1.5555555555556p-2},
        {"square root of 2",sqrt_down(2),0x1.6a09e667f3bccp+0},
        {"square root of 5",sqrt_down(5),0x1.1e3779b97f4a7p+1},
        {"gradual underflow",mul_down(0x1p-1022,0.5),0x1p-1023},
        {"subnormal operands",add_down(0x1p-1074,0x1p-1074),0x1p-1073},
        {"subnormal product",mul_down(0x1p-1074,0x1p+52),0x1p-1022},
        {"downward underflow",mul_down(-0x1p-1074,0.5),-0x1p-1074},
    };
    for(const auto& test:cases) {
        std::uint64_t result,expected;
        std::memcpy(&result,&test.result,sizeof result);
        std::memcpy(&expected,&test.expected,sizeof expected);
        if(result!=expected) rounding_failure(test.name);
    }
    if(std::fegetround()!=FE_DOWNWARD) rounding_failure("fegetround");
}
struct BinaryCoefficients { Binary mass,potential,bb,bd,dd,elliptic,cov_bb,cov_bd,cov_dd; };
using BinaryJet=std::array<Binary,3>;
using BinaryAngular=std::array<BinaryJet,3>;
inline bool positive(Binary value) {return value.lo>0;}
inline void floor_potential(Binary& value) {value.lo=std::max(value.lo,double(AXIAL+4));}
inline Binary intersect(Binary first,Binary second) {
    Binary result(std::max(first.lo,second.lo),std::min(first.hi,second.hi));
    if(!(result.lo<=result.hi)) throw std::runtime_error("disjoint enclosures");
    return result;
}
inline BinaryJet convert(const Jet& input) {return {Binary(input[0]),Binary(input[1]),Binary(input[2])};}
