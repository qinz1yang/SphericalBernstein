#include <csignal>
#include "correction.hpp"
#include "decimal.hpp"

#include <iostream>

struct Certificate {
    Correction graph;
    std::map<std::pair<int,int>,GraphRadial> radial_cache;
    std::map<std::pair<int,int>,Angular> angular_cache;
    long leaves=0;
    long attempts=0;
    int deepest=0;
    Binary displacement_limit=Binary(Interval(1)/50);
    Binary tilt_limit=Binary(Interval(3)/4);
    double displacement_square=0;
    double tilt_minimum=1;

    std::pair<Binary,Binary> bounds(const Correction::Inputs& data) const {
        const auto& [s,v,a,as,g,gs,gv,height]=data;
        const Field axial=1-s, focal=1-v, pair=v*focal, cube=s*square(s);
        const Field trig=1/root(1+pair*square(g));
        const Field length=root(1+cube*v*square(a));
        const Field nt=1+(3*(1-2*v)*g+6*pair*gv)*square(trig);
        const Field nb=-(3*a+2*s*as)*nt+6*s*focal*gs*a*square(trig);
        const Field nr=-s*a*nt+axial*nb, nz=-a*nt-nb;
        const Field norm=root(square(length)*square(nt)+square(s)*(axial*v*square(nb)+9*focal*square(a)));
        const Field normal_r=(nr+3*focal*a*g)*trig/norm;
        const Field normal_l=(v*nr*g-3*a)*trig/norm;
        const Field normal_z=nz/norm, normal_t=nt/norm;
        const Field angle_sq=cube*v*square(height);
        const Field multiplier=length*height*circular(angle_sq,1)/circular(angle_sq,0);
        const Field denominator=1+cube*v*multiplier*normal_z;
        const Field plane=(trig+square(s)*v*multiplier*normal_r)/denominator;
        const Field turn=(trig*g+square(s)*multiplier*normal_l)/denominator;
        const Field high=(a+multiplier*normal_t)/denominator;

        const Binary rad=s.value, ang=v.value, az=axial.value, fc=focal.value, pr=pair.value;
        const Binary ar=plane.value+2*rad*plane.rs;
        const Binary br=turn.value+2*rad*turn.rs;
        const Binary er=3*high.value+2*rad*high.rs;
        const Binary left=6*plane.av-turn.value;
        const Binary middle=plane.value+3*(1-2*ang)*turn.value+6*pr*turn.av;
        const Binary right=3*high.value+6*ang*high.av;
        const Binary first=rad*plane.value+az*ar, second=rad*turn.value+az*br, third=rad*high.value+az*er;
        const Binary ur=second*fc*right-third*middle;
        const Binary ul=-first*right+ang*third*left;
        const Binary uz=-plane.value*(fc*br*right-er*middle)+fc*turn.value*(ar*right-ang*er*left)
                         -high.value*(ar*middle-pr*br*left);
        const Binary ut=first*middle-pr*second*left;
        const Binary norm_sq=square(rad)*(ang*square(ur)+fc*square(ul)+az*rad*ang*square(uz))+square(ut);
        const Binary pairing=square(rad)*(ang*ur*normal_r.value+fc*ul*normal_l.value+
                             az*rad*ang*uz*normal_z.value)+ut*normal_t.value;
        const Binary tilt=pairing/root(norm_sq)/circular(angle_sq,0).value;
        return {angle_sq.value,tilt};
    }

    bool leaf(int rd,int ri,int ad,int ai) {
        const auto row=std::pair(rd,ri), col=std::pair(ad,ai);
        auto radial=radial_cache.find(row);
        if(radial==radial_cache.end())
            radial=radial_cache.emplace(row,graph.radial(Cell(rd,ri))).first;
        auto angular=angular_cache.find(col);
        if(angular==angular_cache.end())
            angular=angular_cache.emplace(col,graph.profiles.angular(Cell(ad,ai))).first;
        try {
            const auto [displacement,tilt]=bounds(graph.inputs(radial->second,angular->second));
            if(displacement.hi>=square(displacement_limit).lo || tilt.lo<=tilt_limit.hi) return false;
            displacement_square=std::max(displacement_square,displacement.hi);
            tilt_minimum=std::min(tilt_minimum,tilt.lo);
            return true;
        } catch(const Unresolved&) {return false;}
    }

    void visit(int rd,int ri,int ad,int ai) {
        ++attempts;
        if(leaf(rd,ri,ad,ai)) {
            ++leaves;
            deepest=std::max(deepest,rd+ad);
            return;
        }
        if(rd+ad>=34) {
            std::cerr<<"Unresolved cell "<<rd<<' '<<ri<<' '<<ad<<' '<<ai<<'\n';
            throw Unresolved{};
        }
        if(rd-2<=ad) {
            visit(rd+1,2*ri,ad,ai);
            visit(rd+1,2*ri+1,ad,ai);
        } else {
            visit(rd,ri,ad+1,2*ai);
            visit(rd,ri,ad+1,2*ai+1);
        }
    }
};

static int checked_main(int argc,char** argv) {
    if (argc != 1 && argc != 5) throw std::runtime_error("Invalid arguments");
    const int first = argc == 5 ? decimal_natural(argv[1]) : 0;
    const int stop = argc == 5 ? decimal_natural(argv[2]) : 32;
    const int left = argc == 5 ? decimal_natural(argv[3]) : 0;
    const int right = argc == 5 ? decimal_natural(argv[4]) : 8;
    if (first < 0 || first >= stop || stop > 32 || left < 0 || left >= right || right > 8) throw std::runtime_error("Invalid arguments");
    rounding();
    Certificate certificate;
    for(int row=first;row<stop;++row) for(int col=left;col<right;++col) certificate.visit(5,row,3,col);
    const auto displacement=static_cast<long>(std::ceil(std::ldexp(certificate.displacement_square,48)));
    const auto tilt=static_cast<long>(std::floor(std::ldexp(certificate.tilt_minimum,24)));
    std::cout<<"cover "<<certificate.leaves<<' '<<certificate.attempts<<' '<<certificate.deepest<<'\n'
             <<"displacement squared <= "<<displacement<<" / "<<(1L<<48)<<'\n'
             <<"tilt cosine >= "<<tilt<<" / "<<(1L<<24)<<'\n';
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
