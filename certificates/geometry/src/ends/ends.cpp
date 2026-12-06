#include <iostream>
#include <string>
#include "chart.hpp"

namespace fast_geometry {
#include "barrier.inc"

void visit(Source& source, double left,double right,double bottom,double top,bool axial,int depth,Box cut_ax,Box cut_bind) {
    const double mid=(left+right)/2,center=(bottom+top)/2;
    auto extent=[](double low,double high){return ::Box(energy_interval::from_double(low).lo,energy_interval::from_double(high).hi);};
    try {
        centered.record();wall_center.record();
        const auto point=evaluate(source,extent(mid,mid),extent(center,center),axial,moving_parameter,cut_ax,cut_bind);
        centered.enclose();wall_center.enclose();
        if(!point.active)wall_center.mode=0;
        auto region=evaluate(source,extent(left,right),extent(bottom,top),axial,moving_parameter,cut_ax,cut_bind);
        if(!region.active || (region.mass.lo>0 && region.margin.lo>1 && region.robin.lo> (axial?-32:-2))) {
            std::cout<<left<<' '<<right<<' '<<bottom<<' '<<top<<' '<<region.active<<' '<<region.margin.lo<<' '<<region.margin.hi<<' '<<region.robin.lo<<' '<<region.mass.lo<<'\n';
            return;
        }
        if(depth>=30)std::cerr<<"margin "<<region.margin.lo<<" robin "<<region.robin.lo<<'\n';
    } catch(const Unresolved&) {}
    if(depth>=30)throw std::runtime_error("unresolved at "+std::to_string(mid)+","+std::to_string(center));
    if(depth%2==0){visit(source,left,mid,bottom,top,axial,depth+1,cut_ax,cut_bind);visit(source,mid,right,bottom,top,axial,depth+1,cut_ax,cut_bind);}
    else{visit(source,left,right,bottom,center,axial,depth+1,cut_ax,cut_bind);visit(source,left,right,center,top,axial,depth+1,cut_ax,cut_bind);}
}
}
static mpq_class decimal_rational(const std::string& text){
    const auto slash=text.find('/');
    const std::string top=text.substr(0,slash),bottom=slash==std::string::npos?"1":text.substr(slash+1);
    auto digits=[](const std::string& part){return !part.empty() && part.find_first_not_of("0123456789")==std::string::npos;};
    if(!digits(top) || !digits(bottom) || bottom.find_first_not_of('0')==std::string::npos) throw std::runtime_error("Expected a positive decimal rational, got '"+text+"'");
    mpq_class value(top+"/"+bottom,10);
    value.canonicalize();
    return value;
}
int main(int argc,char** argv){
    try {
        if(argc!=4)throw std::runtime_error("axial|binding axial_cut_squared binding_cut_squared");
        rounding();
        const energy_interval::Data data("tables/folded-base.model","auxiliary/spline.model");
        fast_geometry::Source source(data,4,true);
        const bool axial=std::string(argv[1])=="axial";
        if(!axial && std::string(argv[1])!="binding")return 2;
        std::cout<<std::hexfloat;
        fast_geometry::visit(source,0,1,0,1,axial,0,Binary(::Box::rational(decimal_rational(argv[2]))),Binary(::Box::rational(decimal_rational(argv[3]))));
        if(std::fetestexcept(FE_INVALID|FE_DIVBYZERO|FE_OVERFLOW))throw std::runtime_error("nonfinite arithmetic");
        std::cout<<"complete\n";
        if(!(std::cout<<std::flush))throw std::runtime_error("Write error on standard output");
    }catch(const std::exception& err){std::cerr<<err.what()<<'\n';return 1;}
}
