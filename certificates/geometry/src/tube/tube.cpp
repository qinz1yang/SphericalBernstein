#include <iostream>
#include <cmath>
#include <chrono>
#include "interval-elementary.hpp"
#include "binary.hpp"
#include "decimal.hpp"
bool witness_mode=false;
Binary witness_height;
#include "moving-chart.hpp"

struct Cover {
    fast_geometry::Source& source;
    long leaves=0;
    std::array<double,6> maxima{};
    const std::array<double,6> limits{3,12,1536,96,32768,3};
    void visit(Box radial,Box wall,int depth){
        using namespace energy_interval;
        try {
            auto values=source.enclose(radial,wall,midpoint(radial),midpoint(wall)).second;
            auto candidate=maxima;
            for(int index=0;index<6;++index){
                auto value=values[index+1].val();
                double bound=std::max(-value.lo,value.hi);
                if(!(bound<limits[index])){
                    if(depth>=48)std::cerr<<"failed tensor "<<index<<' '<<bound<<'\n';
                    throw Unresolved{};
                }
                candidate[index]=std::max(candidate[index],bound);
            }
            maxima=candidate;
            ++leaves;
            return;
        } catch(const Unresolved&) {}
        if(depth>=48 || leaves>=10000000){
            std::cerr<<"box "<<Binary(radial).lo<<' '<<Binary(radial).hi<<' '<<Binary(wall).lo<<' '<<Binary(wall).hi<<" leaves "<<leaves<<'\n';
            throw std::runtime_error("subdivision exhausted");
        }
        bool split=(radial.hi<=ratio(1,8).hi ? depth%3!=2 : depth%2==0) || (radial.lo==0 && radial.hi>ratio(1,1L<<24).hi);
        Box region=split?radial:wall,mid=midpoint(region),low(region.lo,mid.hi),high(mid.lo,region.hi);
        visit(split?low:radial,split?wall:low,depth+1);
        visit(split?high:radial,split?wall:high,depth+1);
    }
};

int main(int argc,char** argv) try {
    using namespace energy_interval;
    if(argc!=6)return 2;
    int low=decimal_natural(argv[1]),high=decimal_natural(argv[2]),den=decimal_natural(argv[3]),start=decimal_natural(argv[4]),end=decimal_natural(argv[5]);
    if(!((den==192 && low>=0 && low<64 && high==low+1) || (den==7 && low==3 && high==3)) || start<0 || start>end || end>32)return 2;
    rounding();
    fast_geometry::slab=hull(ratio(low,den),ratio(high,den));
    fast_geometry::reference_d=midpoint(fast_geometry::slab);
    fast_geometry::slab.lo=2*fast_geometry::reference_d.lo-fast_geometry::slab.hi;
    const Data data("tables/folded-base.model","auxiliary/spline.model");
    fast_geometry::Source source(data,4,true,"nodal");
    witness_mode=true;
    source.enclose(ratio(1,2),0,ratio(1,2),0);
    witness_mode=false;
    std::cout<<"witness "<<low<<' '<<high<<' '<<den<<std::hexfloat<<' '<<witness_height.lo<<' '<<witness_height.hi<<std::endl;
    for(int row=start;row<end;++row){
        Cover proof{source};
        for(int col=0;col<16;++col)proof.visit(hull(ratio(row,32),ratio(row+1,32)),hull(ratio(col,64),ratio(col+1,64)),0);
        if(std::fetestexcept(FE_INVALID|FE_OVERFLOW|FE_DIVBYZERO))return 1;
        std::cout<<"row "<<low<<' '<<high<<' '<<den<<' '<<row<<' '<<proof.leaves;
        for(auto value:proof.maxima)std::cout<<' '<<value;
        std::cout<<std::endl;
    }
    return !!std::fetestexcept(FE_INVALID|FE_OVERFLOW|FE_DIVBYZERO);
} catch(const Unresolved&){std::cerr<<"witness unresolved\n";return 1;} catch(const std::exception& error){std::cerr<<error.what()<<'\n';return 1;}
