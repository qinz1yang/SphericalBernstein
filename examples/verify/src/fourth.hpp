#pragma once
#include "binary.hpp"

using AxisJet=std::array<Binary,5>;
constexpr int choose4[5][5]={{1},{1,1},{1,2,1},{1,3,3,1},{1,4,6,4,1}};

inline AxisJet jet_product(const AxisJet& left,const AxisJet& right) {
    AxisJet result{};
    for(int order=0;order<=4;++order) for(int index=0;index<=order;++index)
        result[order]=result[order]+choose4[order][index]*left[index]*right[order-index];
    return result;
}

inline AxisJet stretch_jet(Binary value,Binary tau,Binary s) {
    AxisJet result{value};
    Binary den=tau+(1-tau)*s,step=-(1-tau)/den;
    result[1]=tau/square(den);
    for(int order=2;order<=4;++order) result[order]=order*step*result[order-1];
    return result;
}

inline AxisJet binding_jet(Binary gate,Binary s) {
    Binary den=gate+(1-gate)*s;
    AxisJet result{1/(den*root(den))};
    for(int order=1;order<=4;++order) result[order]=-(2*order+1)*result[order-1]*(1-gate)/(2*den);
    return result;
}

inline AxisJet composed(const AxisJet& outer,const AxisJet& inner) {
    const Binary first_squared=square(inner[1]);
    return {outer[0],outer[1]*inner[1],outer[2]*first_squared+outer[1]*inner[2],
            outer[3]*first_squared*inner[1]+3*outer[2]*inner[1]*inner[2]+outer[1]*inner[3],
            outer[4]*square(first_squared)+6*outer[3]*first_squared*inner[2]
            +outer[2]*(3*square(inner[2])+4*inner[1]*inner[3])+outer[1]*inner[4]};
}

inline Binary fourth(const Chebyshev::Taylor& center,const Chebyshev::Taylor& bounds,const Cell& cell) {
    Interval value=Interval::hull(-bounds[8],bounds[8]);
    for(int term=7;term>=4;--term) value=center[term]+(cell.box-cell.middle)*(value/(term-3));
    return Binary(Interval::intersect(value,Interval::hull(-bounds[4],bounds[4])));
}

inline AxisJet polynomial_jet(const Chebyshev::Taylor& middle,const Chebyshev::Taylor& bounds,const Cell& cell) {
    auto low=Chebyshev::enclose(middle,bounds,cell.box-cell.middle,3);
    return {Binary(low[0]),Binary(low[1]),Binary(low[2]),Binary(low[3]),fourth(middle,bounds,cell)};
}
