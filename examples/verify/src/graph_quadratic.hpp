#pragma once
#include "quadratic.hpp"
#include "correction.hpp"

using TaylorScalar=Quadratic;

struct TaylorBox {
    Binary radial_step,angular_step;
    TaylorScalar field(const Field& box,const Field& point) const {
        TaylorScalar::Linear first={point.rs*radial_step,point.av*angular_step};
        TaylorScalar::Second factors={square(radial_step)/2,radial_step*angular_step,square(angular_step)/2};
        TaylorScalar::Second second={point.rr*factors[0],point.ra*factors[1],point.aa*factors[2]};
        TaylorScalar::Second remainder={(box.rr-point.rr)*factors[0],(box.ra-point.ra)*factors[1],(box.aa-point.aa)*factors[2]};
        return {point.value,first,second,TaylorScalar::even_range(remainder),box.value};
    }
    TaylorScalar first_order(Binary range,Binary point,Binary dr,Binary da,Binary pr,Binary pa) const {
        return {point,{pr*radial_step,pa*angular_step},{},symmetric(radial_step*(dr-pr))+symmetric(angular_step*(da-pa)),range};
    }
    Jet2<TaylorScalar> jet(const Field& box,const Field& point,const std::array<Binary,4>& full,const std::array<Binary,4>& middle) const {
        Field dr(box.rs,box.rr,box.ra,full[3],full[2],full[1]);
        Field mr(point.rs,point.rr,point.ra,middle[3],middle[2],middle[1]);
        Field da(box.av,box.ra,box.aa,full[2],full[1],full[0]);
        Field ma(point.av,point.ra,point.aa,middle[2],middle[1],middle[0]);
        return {field(box,point),field(dr,mr),field(da,ma),
                first_order(box.rr,point.rr,full[3],full[2],middle[3],middle[2]),
                first_order(box.ra,point.ra,full[2],full[1],middle[2],middle[1]),
                first_order(box.aa,point.aa,full[1],full[0],middle[1],middle[0])};
    }
};
inline GraphDelta quadratic_delta(const Correction::Inputs& box,const Correction::Inputs& point,
                                  const Correction::Thirds& high,const Correction::Thirds& high_point) {
    TaylorBox domain{Binary(symmetric(box[0].value-point[0].value).hi),Binary(symmetric(box[1].value-point[1].value).hi)};
    std::array<Jet2<TaylorScalar>,8> fields;
    for(size_t index=0;index<fields.size();++index) fields[index]=domain.jet(box[index],point[index],high[index],high_point[index]);
    fields[2].rr=fields[3].rs;
    fields[4].rr=fields[5].rs;
    fields[4].ra=fields[5].av;
    fields[4].aa=fields[6].av;
    const auto result=std::apply([](auto... values){return graph_delta(values...);},fields);
    return {result.mass_ratio.range,result.potential.range,result.bb.range,result.bd.range,result.dd.range,
            result.cov_bb.range,result.cov_bd.range,result.cov_dd.range};
}
