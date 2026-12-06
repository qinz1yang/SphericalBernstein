#include <iostream>
#include <chrono>
#include "local.hpp"
#include "decimal.hpp"
namespace fast_geometry {
struct Cover {
    Source& source;
    int visits=0, leaves=0;
    double maximum=0, minimum=1e100, ratio_limit=0;
    int fiber=0;
    double divider_ratio=0;
    std::ostream* records=nullptr;
    Box mass;
    void visit(::Box radial,::Box wall,int depth) {
        if(++visits>100000 || depth>32) throw std::runtime_error("Cover limit");
        try {
            centered.record();
            source.chart(energy_interval::midpoint(radial),energy_interval::midpoint(wall));
            centered.enclose();
            auto center=source.chart(radial,wall);
            centered.mode=0;
            const auto& graph=center.graph;
            Series s=Box(radial),v=Box(energy_interval::angle_value(wall));
            s.term[1][0]=v.term[0][1]=1;
            auto scale=center.axial_scale.val();
            {
#include "minors.inc"
            auto gap=(a*(sq(a)-3*pair*sq(b))-v*b*(3*sq(a)-pair*sq(b))).val();
            auto profile=(plane_sq+sq(s)*v*sq(e)).val();
            auto descent=profile+(s*ax*ds(plane_sq+sq(s)*v*sq(e))).val();
            auto determinant=other_minor_sq.val()+Box(slab)*axial_minor_sq.val();
            if(std::min({gap.lo,profile.lo,determinant.lo,scale.lo,descent.lo})<=0) throw Unresolved{};
            auto scale3=scale*square(scale);
            auto raw_d=square(scale3)*determinant;
            auto coefficient=root(profile)/(root(gap)*raw_d*root(root(raw_d)));
            auto ratio=Box(coefficient.hi)/Box(coefficient.lo);
            if(ratio.hi>ratio_gate || coefficient.hi>256 || coefficient.lo<0x1p-12 || bound_exp>300) throw Unresolved{};
            auto divider=root(norm_sq.val())*determinant*gap*scale;
            for(int power=0;power<4;++power) divider=divider*scale3;
            divider_ratio=std::max(divider_ratio,(Box(divider.hi)/Box(divider.lo)).hi);
            fiber=std::max(fiber,bound_exp);
            auto widths=Box(::Box(radial.hi-radial.lo,radial.hi-radial.lo));
            auto angular=energy_interval::angle_value(wall);
            widths=widths*Box(::Box(angular.hi-angular.lo,angular.hi-angular.lo));
            auto moment=Box(40)*widths*square(s.val())*s.val()*root(s.val())*ax.val()*root(v.val());
            mass=mass+moment*square(coefficient)*Box(std::ldexp(1.,2*bound_exp));
            if(records) *records<<radial.lo<<' '<<radial.hi<<' '<<wall.lo<<' '<<wall.hi<<' '<<std::hexfloat<<coefficient.lo<<' '<<coefficient.hi<<' '<<bound_exp<<'\n';
            maximum=std::max(maximum,coefficient.hi);
            minimum=std::min(minimum,coefficient.lo);
            ratio_limit=std::max(ratio_limit,ratio.hi);
            ++leaves;
            return;
            }
        } catch(const Unresolved&) { centered.mode=0; }
        const bool split=depth%2==0;
        auto coord=split?radial:wall, mid=energy_interval::midpoint(coord);
        ::Box low(coord.lo,mid.hi),high(mid.lo,coord.hi);
        visit(split?low:radial,split?wall:low,depth+1);
        visit(split?high:radial,split?wall:high,depth+1);
    }
    int ratio_gate=16;
};
}
int main(int argc,char** argv) {
    using namespace energy_interval;
    try {
        if(argc!=6) return 2;
        rounding();
        const int low=decimal_natural(argv[1]), high=decimal_natural(argv[2]), denom=decimal_natural(argv[3]);
        if(low<0 || high<low || high>denom || denom<=0) return 2;
        fast_geometry::slab=hull(ratio(low,denom),ratio(high,denom));
        fast_geometry::reference_d=midpoint(fast_geometry::slab);
        Data data("inputs/folded-base.model");
        fast_geometry::Source source(data,3);
        fast_geometry::Cover cover{source};
        cover.ratio_gate=decimal_natural(argv[4]);
        std::ofstream records(argv[5]);
        records.exceptions(std::ios::failbit|std::ios::badbit);
        cover.records=&records;
        for(int row=0;row<32;++row) for(int col=0;col<8;++col)
            cover.visit(hull(ratio(row,32),ratio(row+1,32)),hull(ratio(col,32),ratio(col+1,32)),0);
        if(std::fetestexcept(FE_INVALID|FE_DIVBYZERO|FE_OVERFLOW)) return 3;
        records.close();
        std::cout<<low<<' '<<high<<' '<<denom<<" visits "<<cover.visits<<" leaves "<<cover.leaves<<" upper "<<std::hexfloat<<cover.maximum<<" lower "<<cover.minimum<<" ratio "<<cover.ratio_limit<<" divider_ratio "<<cover.divider_ratio<<" fiber_exp "<<cover.fiber<<" squared_mass "<<cover.mass.hi<<'\n';
    } catch(const std::exception& err) { std::cerr<<err.what()<<'\n'; return 1; }
}
