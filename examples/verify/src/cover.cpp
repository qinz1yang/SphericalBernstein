#include <csignal>
#include "axial.hpp"
#include "decimal.hpp"
#include "coefficients.hpp"
#include <iostream>
#include <map>

using Integer = mpz_class;
struct Bounds {
    Integer stiffness, density, weighted, potential, mass_upper, end;
    int leaves = 0;
    void add(const Bounds& other) {
        if (!leaves) { *this = other; return; }
        stiffness = std::min(stiffness, other.stiffness);
        density = std::min(density, other.density);
        weighted = std::max(weighted, other.weighted);
        potential = std::max(potential, other.potential);
        mass_upper = std::max(mass_upper, other.mass_upper);
        end = std::max(end, other.end);
        leaves += other.leaves;
    }
};

struct Cover {
    Profiles profiles;
    std::map<std::pair<int,int>, Angular> angles;
    const Angular& angle(int depth, int index) {
        auto key = std::make_pair(depth,index);
        auto cell = angles.find(key);
        if (cell == angles.end()) cell = angles.emplace(key,profiles.angular(Cell(depth,index))).first;
        return cell->second;
    }
    bool angular(const Radial& radial, int depth, int index, int cap, Bounds& total) {
        const auto& cell = angle(depth,index);
        try {
            const auto values = coefficients(radial.s,cell.cell.box,radial.height,tensor(radial.gates,cell.basis,2));
            const auto weighted = values.mass * (values.potential + 1);
            if (values.elliptic.lo > Interval::rational(mpq_class(1,4096)).lo && weighted.hi < Interval(32768).hi
                && values.potential.hi < Interval(POTENTIAL_CAP).hi && values.mass.hi < Interval(128).hi) {
                total.add({values.elliptic.lo,values.mass.lo,weighted.hi,values.potential.hi,values.mass.hi,radial.s.hi,1});
                return true;
            }
        } catch (const Unresolved&) {}
        if (depth >= cap) return false;
        return angular(radial,depth+1,2*index,cap,total) && angular(radial,depth+1,2*index+1,cap,total);
    }
    void strip(int depth, int index, Bounds& total) {
        Bounds local;
        if (angular(profiles.radial(Cell(depth,index),2),0,0,std::min(10,depth-2),local)) {
            total.add(local);
            return;
        }
        if (depth == 16) {std::cerr << "Unresolved radial strip " << index << '\n'; throw Unresolved{};}
        strip(depth+1,2*index,total);
        strip(depth+1,2*index+1,total);
    }
};

static int checked_main(int argc,char** argv) {
    if (argc != 3) throw std::runtime_error("Invalid arguments");
    int first = decimal_natural(argv[1]), last = decimal_natural(argv[2]);
    if (first < 0 || last > 64 || first >= last) throw std::runtime_error("Invalid arguments");
    Model model(BASE_MODEL);
    Cover cover{Profiles(model),{}};
    for (int index=first; index<last; ++index) {
        Bounds result;
        cover.strip(6,index,result);
        const Integer unit = Interval(1).lo;
        const Integer loss = Interval::floor_div(result.end*result.weighted+unit*result.stiffness-1,unit*result.stiffness);
        std::cout << index << ' ' << result.leaves << ' ' << loss << ' ' << Interval::floor_div(result.potential+unit-1,unit) << std::endl;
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
