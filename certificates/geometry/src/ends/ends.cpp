#include <iostream>
#include <string>
#include "chart.hpp"

namespace fast_geometry {
#include "barrier.inc"

void visit(Source& source, double left,double right,double bottom,double top,bool axial,bool core,int depth,Box cut_ax,Box cut_bind) {
    const double mid=(left+right)/2,center=(bottom+top)/2;
    auto extent=[](double low,double high){return ::Box(energy_interval::from_double(low).lo,energy_interval::from_double(high).hi);};
    try {
        centered.record();wall_center.record();
        const auto point=evaluate(source,extent(mid,mid),extent(center,center),axial,core,moving_parameter,cut_ax,cut_bind);
        centered.enclose();wall_center.enclose();
        if(!point.active)wall_center.mode=0;
        auto region=evaluate(source,extent(left,right),extent(bottom,top),axial,core,moving_parameter,cut_ax,cut_bind);
        if(!region.active || (region.mass.lo>0 && region.margin.lo>1 && region.robin.lo> (axial?-32:-2))) {
            std::cout<<left<<' '<<right<<' '<<bottom<<' '<<top<<' '<<region.active<<' '<<region.margin.lo<<' '<<region.margin.hi<<' '<<region.robin.lo<<' '<<region.mass.lo<<'\n';
            return;
        }
        if(depth>=30)std::cerr<<"margin "<<region.margin.lo<<" robin "<<region.robin.lo<<'\n';
    } catch(const Unresolved&) {}
    if(depth>=30)throw std::runtime_error("unresolved at "+std::to_string(mid)+","+std::to_string(center));
    if(depth%2==0){visit(source,left,mid,bottom,top,axial,core,depth+1,cut_ax,cut_bind);visit(source,mid,right,bottom,top,axial,core,depth+1,cut_ax,cut_bind);}
    else{visit(source,left,right,bottom,center,axial,core,depth+1,cut_ax,cut_bind);visit(source,left,right,center,top,axial,core,depth+1,cut_ax,cut_bind);}
}
}
int main(int argc,char** argv){
    try {
        const std::string mode=argc==5?argv[1]:"";
        if(mode!="axial" && mode!="binding" && mode!="core")
            throw std::runtime_error("axial|binding|core axial_cut_squared binding_cut_squared barrier_matrix");
        const mpq_class axial_cut=decimal_rational(argv[2]),binding_cut=decimal_rational(argv[3]);
        if(axial_cut<0 || binding_cut<0)throw std::runtime_error("Cut parameters must be nonnegative");
        fast_geometry::barrier_matrix=argv[4];
        rounding();
        const energy_interval::Data data("tables/folded-base.model","auxiliary/spline.model");
        fast_geometry::Source source(data,4,true);
        const bool axial=mode!="binding",core=mode=="core";
        std::cout<<std::hexfloat;
        fast_geometry::visit(source,0,1,0,1,axial,core,0,Binary(::Box::rational(axial_cut)),Binary(::Box::rational(binding_cut)));
        if(std::fetestexcept(FE_INVALID|FE_DIVBYZERO|FE_OVERFLOW))throw std::runtime_error("nonfinite arithmetic");
        std::cout<<"complete\n";
        if(!(std::cout<<std::flush))throw std::runtime_error("Write error on standard output");
    }catch(const std::exception& err){std::cerr<<err.what()<<'\n';return 1;}
}
