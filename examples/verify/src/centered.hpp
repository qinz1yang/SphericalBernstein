#pragma once
#include "binary.hpp"

struct First {
    Binary value, radial, angular;
    First(int number=0):value(number) {}
    First(Binary number,Binary ds,Binary dv):value(number),radial(ds),angular(dv) {}
    friend First operator-(First entry) {return {-entry.value,-entry.radial,-entry.angular};}
    friend First operator+(First a,First b) {return {a.value+b.value,a.radial+b.radial,a.angular+b.angular};}
    friend First operator-(First a,First b) {return a+(-b);}
    friend First operator*(First a,First b) {return {a.value*b.value,a.radial*b.value+a.value*b.radial,a.angular*b.value+a.value*b.angular};}
    friend First operator/(First a,First b) {auto quotient=a.value/b.value;return {quotient,(a.radial-quotient*b.radial)/b.value,(a.angular-quotient*b.angular)/b.value};}
    friend First square(First a) {return {square(a.value),2*a.value*a.radial,2*a.value*a.angular};}
    friend First root(First a) {auto out=root(a.value);return {out,a.radial/(2*out),a.angular/(2*out)};}
};
inline bool positive(First value) {return positive(value.value);}
inline void floor_potential(First& value) {floor_potential(value.value);}
struct FirstCoefficients {First mass,potential,bb,bd,dd,elliptic,cov_bb,cov_bd,cov_dd;};
using FullJet=std::array<Binary,4>;
using FullTensor=std::array<FullJet,4>;
inline FullJet full(const Jet& input) {return {Binary(input[0]),Binary(input[1]),Binary(input[2]),Binary(input[3])};}
struct Data {
    Binary range,center;
    FullJet height{},height_center{};
    std::vector<FullJet> rows,centers;
};
inline BinaryCoefficients centered(const Data& rad,const Data& ang) {
    FullTensor jets{},points{};
    for(int ds=0;ds<=3;++ds) for(int dv=0;ds+dv<=3;++dv)
        for(size_t index=0;index<rad.rows.size();++index) {
            jets[ds][dv]=jets[ds][dv]+rad.rows[index][ds]*ang.rows[index][dv];
            if(ds+dv<=2) points[ds][dv]=points[ds][dv]+rad.centers[index][ds]*ang.centers[index][dv];
        }
    const auto delta_s=rad.range-rad.center,delta_v=ang.range-ang.center;
    std::array<First,3> height;
    std::array<std::array<First,3>,3> tensor{};
    for(int ds=0;ds<=2;++ds) {
        height[ds]={intersect(rad.height[ds],rad.height_center[ds]+delta_s*rad.height[ds+1]),rad.height[ds+1],0};
        for(int dv=0;ds+dv<=2;++dv) {
            auto tight=intersect(jets[ds][dv],points[ds][dv]+delta_s*jets[ds+1][dv]+delta_v*jets[ds][dv+1]);
            tensor[ds][dv]={tight,jets[ds+1][dv],jets[ds][dv+1]};
        }
    }
    auto box=evaluate_coefficients<First,decltype(height),decltype(tensor),FirstCoefficients>({rad.range,1,0},{ang.range,0,1},height,tensor);
    auto point=evaluate_coefficients<Binary,FullJet,FullTensor,BinaryCoefficients>(rad.center,ang.center,rad.height_center,points);
    auto tighten=[&](First value,Binary at){return intersect(value.value,at+delta_s*value.radial+delta_v*value.angular);};
    return {tighten(box.mass,point.mass),tighten(box.potential,point.potential),{},{},{},{},tighten(box.cov_bb,point.cov_bb),tighten(box.cov_bd,point.cov_bd),tighten(box.cov_dd,point.cov_dd)};
}
