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
            auto gap=a*(sq(a)-3*pair*sq(b))-v*b*(3*sq(a)-pair*sq(b));
            auto det=other_minor_sq+Series(Box(slab))*axial_minor_sq;
            if(std::min({norm_sq.val().lo,det.val().lo,gap.val().lo,scale.lo})<=0) throw Unresolved{};
            auto divider=root(norm_sq.val())*det.val()*gap.val()*scale;
            auto scale3=scale*square(scale);
            for(int index=0;index<4;++index) divider=divider*scale3;
            auto ratio=(Box(divider.hi)/Box(divider.lo)).hi;
            if(ratio>ratio_gate) throw Unresolved{};
            auto logarithm=[&](auto deriv){return 13*deriv(center.axial_scale).val()/scale+deriv(norm_sq).val()/(2*norm_sq.val())+deriv(det).val()/det.val()+deriv(gap).val()/gap.val();};
            auto radial_log=logarithm(ds),angular_log=logarithm(dv);
            auto magnitude=[](Box value){return Box(std::max(-value.lo,value.hi));};
            auto positive_root=[](Box value){return root(Box(std::max(0.,value.lo),std::max(0.,value.hi)));};
            auto rad_weight=2*s.val()*positive_root(ax.val()*v.val());
            auto ang_weight=6*v.val()*positive_root(fo.val());
            auto osc=root(square(rad_weight*(Box(radial_log.hi)-Box(radial_log.lo)))+square(ang_weight*(Box(angular_log.hi)-Box(angular_log.lo))));
            auto scalar=fiber_bound.val();
            auto beta=positive_root(ax.val()*v.val())*(scalar+2*s.val()*(ds(fiber_bound).val()+scalar*magnitude(radial_log)));
            auto delta=3*positive_root(fo.val())*(scalar+2*v.val()*(dv(fiber_bound).val()+scalar*magnitude(angular_log)));
            auto fiber_scalar=positive_root(s.val()*v.val())*scalar/Box(divider.lo);
            auto fiber_grad=root(square(beta)+square(delta))/Box(divider.lo);
            if(!std::isfinite(fiber_grad.hi) || !std::isfinite(fiber_scalar.hi)) throw Unresolved{};
            *records<<radial.lo<<' '<<radial.hi<<' '<<wall.lo<<' '<<wall.hi<<' '<<std::hexfloat<<ratio<<' '<<osc.hi<<' '<<fiber_scalar.hi<<' '<<fiber_grad.hi<<' '<<divider.lo<<' '<<divider.hi<<' '<<radial_log.lo<<' '<<radial_log.hi<<' '<<angular_log.lo<<' '<<angular_log.hi<<'\n';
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
        fast_geometry::Source source(data,4);
        fast_geometry::Cover cover{source};
        cover.ratio_gate=decimal_natural(argv[4]);
        std::ofstream records(argv[5]);
        records.exceptions(std::ios::failbit|std::ios::badbit);
        cover.records=&records;
        for(int row=0;row<32;++row) for(int col=0;col<8;++col)
            cover.visit(hull(ratio(row,32),ratio(row+1,32)),hull(ratio(col,32),ratio(col+1,32)),0);
        if(std::fetestexcept(FE_INVALID|FE_DIVBYZERO|FE_OVERFLOW)) return 3;
        records.close();
        std::cout<<low<<' '<<high<<' '<<denom<<" visits "<<cover.visits<<" leaves "<<cover.leaves<<'\n';
    } catch(const std::exception& err) { std::cerr<<err.what()<<'\n'; return 1; }
}
