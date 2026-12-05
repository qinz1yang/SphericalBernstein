static_assert(std::numeric_limits<double>::is_iec559 &&
              std::numeric_limits<double>::digits == 53 &&
              std::numeric_limits<double>::max_exponent == 1024);

inline double add_down(double left,double right) {asm("addsd %1,%0" : "+x"(left) : "x"(right)); return left;}
inline double mul_down(double left,double right) {asm("mulsd %1,%0" : "+x"(left) : "x"(right)); return left;}
inline double div_down(double left,double right) {asm("divsd %1,%0" : "+x"(left) : "x"(right)); return left;}
inline double sqrt_down(double value) {asm("sqrtsd %0,%0" : "+x"(value)); return value;}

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

inline void rounding() {
    if(std::fesetround(FE_DOWNWARD) || (_mm_getcsr() & 0xe040) != 0x2000) throw std::runtime_error("rounding mode");
}
