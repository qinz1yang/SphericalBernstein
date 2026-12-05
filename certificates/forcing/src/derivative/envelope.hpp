inline Series major(Series value) {
    for(int row=0;row<=order;++row) for(int col=0;row+col<=order;++col) {
        auto& entry=value.term[row][col];
        entry=Box(std::max(-entry.lo,entry.hi));
    }
    return value;
}
inline Series ellipse, fiber_bound;
inline int bound_exp;
inline void capture(Series radius,Series angle,const Series& correction,Series first,Series second,Series third,Series fourth,Series nfirst,Series nsecond,Series nthird,Series nfourth) {
    const int previous=order;
    order=3;
    auto argument=major(radius)*major(radius)*major(radius)*major(angle)*correction*correction;
    argument.term[0][0]=0;
    auto trig=2*(1+argument*(1+argument*(1+argument)));
    std::array<Series,4> bases{first,second,third,fourth}, normals{nfirst,nsecond,nthird,nfourth};
    std::array<Series,4> raw;
    for(int index=0;index<4;++index) raw[index]=(major(bases[index])+major(normals[index])*correction)*trig;
    auto scale=Box(std::max(1.,raw[3].val().hi));
    auto increment=raw[3];
    increment.term[0][0]=0;
    increment=increment*Series(Box(1)/scale);
    auto reciprocal=(1+increment*(1+increment*(1+increment)))*Series(Box(1)/scale);
    auto a=raw[0]*reciprocal,b=raw[1]*reciprocal,e=raw[2]*reciprocal;
    auto s=major(radius),v=major(angle),ax=major(1-radius),fo=major(1-angle);
    auto pair=major(angle*(1-angle)),parity=major(1-2*angle);
    Series parameter=2;
    order=2;
#include "major.inc"
    order=1;
    auto wall=a*(sq(a)+3*pair*sq(b))+v*b*(3*sq(a)+pair*sq(b));
    auto determinant=other_minor_sq+parameter*axial_minor_sq;
    auto orbit=(sq(a)+pair*sq(b))*(ur+ul)+2*a*b*(fo*ul+v*ur)+s*uz*wall;
    auto power12=Series(1);
    raw[3].term[0][0]=scale;
    for(int index=0;index<12;++index) power12=power12*raw[3];
    fiber_bound=power12*(section*wall+3*determinant*orbit);
    order=previous;
}
