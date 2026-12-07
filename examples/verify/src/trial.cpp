#include <csignal>
#ifndef GRAPH_BOUNDS
#error "trial evaluates the center through data/graph.table and must be built with -DGRAPH_BOUNDS"
#endif
#include "axial.hpp"
#include "decimal.hpp"
#include <iomanip>
#include "binary.hpp"
#ifdef GRAPH_BOUNDS
#include "graph_table.hpp"
#endif
#include <iostream>

#if AXIAL == 4
constexpr int trials[3][17]={{0,2,6,13,22,34,53,83,111,124,128,126,119,106,88,63,27},
                             {-1,2,7,15,25,38,58,90,118,128,128,120,104,80,45,-7,-91},
                             {-1,2,8,17,29,44,66,99,125,128,118,97,66,27,-18,-44,41}};
#else
constexpr int trials[3][17]={{0,2,6,13,22,35,54,85,112,124,128,125,118,105,86,59,22},
                             {-1,2,7,15,25,38,59,91,118,128,127,119,103,78,42,-13,-105},
                             {-1,2,8,17,29,44,66,100,124,128,118,98,68,29,-17,-46,51}};
#endif
struct AngleData {
    Binary angular, square_value, focal;
    std::vector<BinaryJet> rows;
};

static int checked_main(int argc,char** argv) {
    const bool energy=argc==6 && std::string(argv[3])=="energy";
    if(argc!=3 && argc!=4 && !energy) throw std::runtime_error("Invalid arguments");
    const int modes=energy || argc==3 ? 2 : 3, shift=energy ? decimal_int(argv[5],-4096,4096) : (argc==3 ? -1 : decimal_int(argv[3],-4096,4096));
    const int radial_depth=decimal_natural(argv[1]), angular_depth=decimal_natural(argv[2]);
    if (radial_depth<4 || radial_depth>16 || angular_depth<1 || angular_depth>14) throw std::runtime_error("Invalid arguments");
    rounding();
    Binary potential_multiplier=1;
    if(energy) {
        const int denominator=decimal_natural(argv[4]);
        if(denominator<2 || denominator>4096) throw std::runtime_error("Invalid arguments");
        potential_multiplier=Binary(denominator-1)/(denominator+1);
    }
#ifdef GRAPH_BOUNDS
    Table changes("data/graph.table");
    std::cerr<<"coefficient bounds from data/graph.table: these results hold for the center only together with the containment check of that table\n";
#endif
    Model model(BASE_MODEL);
    Profiles profiles(model);
    const int radial_count=1<<radial_depth, angular_count=1<<angular_depth;
    std::vector<AngleData> angles;
    for(int index=0;index<angular_count;++index) {
        auto cell=Cell(angular_depth,index);
        Binary angular(Binary(cell.box));
        angular.lo=std::max(0.,angular.lo);
        angular.hi=std::min(1.,angular.hi);
        cell.box=square(cell.box);
        const mpz_class center=(cell.box.lo+cell.box.hi)>>1;
        cell.middle={center,center};
        const Binary squared=square(angular);
        AngleData data{angular,squared,root(1-squared),{}};
        for(const auto& row:profiles.angular(cell).basis) data.rows.push_back(convert(row));
        angles.push_back(std::move(data));
    }
    std::array<Binary,6> result{};
    Binary unnormalized_area; double minimum_horizontal=1;
    for(int index=0;index<radial_count;++index) {
        const auto cell=Cell(radial_depth,index);
        const auto radial=profiles.radial(cell,2);
        { Binary squared_radius(radial.s); Binary height(radial.height[0]); minimum_horizontal=std::min(minimum_horizontal,(1/root(1+square(squared_radius)*squared_radius*square(height))).lo); }
        Binary radius_sq(radial.s);
        radius_sq.hi=std::min(1.,radius_sq.hi);
        Binary axial=root(1-radius_sq);
        const auto radius_end=[&](const mpz_class& point){return root(Profiles::map_range(Interval(point,point),1/model.tau));};
        Binary measure(radius_end(cell.box.hi)-radius_end(cell.box.lo));
#if AXIAL == 4
        measure=measure*radius_sq*(1-radius_sq)/angular_count;
#else
        measure=measure*radius_sq*square(1-radius_sq)/angular_count;
#endif
        const Binary tau(model.tau);
        const Binary coord(double(index)/radial_count,double(index+1)/radial_count);
        const int piece=(16*index)/radial_count;
        const Binary offset=16*coord-piece;
        std::vector<BinaryJet> gates;
        for(const auto& gate:radial.gates) gates.push_back(convert(gate));
        Binary value[3], derivative[3];
        for(int mode=0;mode<modes;++mode) {
            const int diff=trials[mode][piece+1]-trials[mode][piece];
            value[mode]=trials[mode][piece]+diff*offset;
            derivative[mode]=32*diff*axial*coord*(1-coord+tau*coord);
        }
        for(const auto& angle:angles) {
            BinaryAngular jets{};
            for(int ds=0;ds<=2;++ds) for(int dv=0;dv<=2-ds;++dv)
                for(std::size_t term=0;term<gates.size();++term)
                    jets[ds][dv]=jets[ds][dv]+gates[term][ds]*angle.rows[term][dv];
            auto geom=evaluate_coefficients<Binary,BinaryJet,BinaryAngular,BinaryCoefficients>(radius_sq,angle.square_value,convert(radial.height),jets);
#ifdef GRAPH_BOUNDS
            changes.apply(geom,coord,angle.square_value);
#endif
            unnormalized_area=unnormalized_area+measure*radius_sq*geom.mass;
            const Binary radial_term=geom.bb*angle.square_value;
            const Binary mixed=3*geom.bd*axial*angle.square_value*(1-angle.square_value);
            const Binary zeroth=9*geom.dd*(1-angle.square_value)-radius_sq*angle.square_value*geom.mass*(potential_multiplier*geom.potential+shift);
            int entry=0;
            for(int row=0;row<modes;++row) for(int col=0;col<=row;++col,++entry) {
                const Binary integrand=radial_term*derivative[row]*derivative[col]
                    +mixed*(derivative[row]*value[col]+derivative[col]*value[row])+zeroth*value[row]*value[col];
                result[entry]=result[entry]+measure*integrand;
            }
        }
    }
    std::cout<<std::fixed<<std::setprecision(0);
    for(int index=0;index<modes*(modes+1)/2;++index) std::cout<<std::floor(result[index].lo)<<' '<<std::ceil(result[index].hi)<<'\n';
#if AXIAL == 4
    std::cout<<"area upper "<<std::ceil((unnormalized_area*16/3*square(square(Binary(22)/7))).hi)<<" base horizontal lower in units of 1/1024 "<<std::floor(1024*minimum_horizontal)<<"\n";
#else
    std::cout<<"area upper "<<std::ceil((unnormalized_area*8/3*square(square(Binary(22)/7))*(Binary(22)/7)).hi)<<" base horizontal lower in units of 1/1024 "<<std::floor(1024*minimum_horizontal)<<"\n";
#endif
    const Binary determinant=result[0]*result[2]-square(result[1]);
    if(!(result[0].hi<0 && determinant.lo>0)) throw NotEstablished("Negative definiteness not established");
    if(modes==3) {
        auto last=determinant*result[5]+2*result[1]*result[3]*result[4]-result[0]*square(result[4])-result[2]*square(result[3]);
        if(!(last.hi<0)) throw NotEstablished("Negative definiteness not established");
    }
    return 0;
}
int main(int argc,char** argv){
    std::signal(SIGPIPE,SIG_IGN);
    try{
        const int status=checked_main(argc,argv);
        std::cout.flush();
        if(!std::cout)throw std::runtime_error("Write error on standard output");
        return status;
    }
    catch(const Unresolved&){std::cerr<<"Unresolved enclosure\n";return 2;}
    catch(const NotEstablished& error){std::cerr<<error.what()<<'\n';return 2;}
    catch(const std::exception& error){std::cerr<<error.what()<<'\n';return 1;}
    catch(...){std::cerr<<"Unexpected exception\n";return 1;}
}
