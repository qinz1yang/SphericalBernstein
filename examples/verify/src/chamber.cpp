#include <csignal>
#include "axial.hpp"
#include "decimal.hpp"
#include "centered.hpp"
#include <iostream>
#include <map>

template<class Number>
struct Forms {
    Number metric_meridian, metric_angle, metric_mixed;
    Number second_meridian, second_angle, second_mixed;
    Number gap, height, orbit_squared, axial_squared;
};

template<class Number, class RadialJet, class AngularJet>
Forms<Number> forms(Number s,Number v,const RadialJet& a,const AngularJet& g){
    const Number axial=1-s,focal=1-v,parity=1-2*v,pair=v*focal;
    const Number square_s=square(s),q_sq=pair*square(g[0][0]),denom=1+q_sq;
    const Number q_angle=3*parity*g[0][0]+6*pair*g[0][1];
    const Number theta_angle=1+q_angle/denom,theta_meridian=2*g[1][0]/denom;
    const Number theta_bb=(4*s*axial*g[2][0]+2*(1-2*s)*g[1][0]
        -4*pair*g[0][0]*s*axial*theta_meridian*g[1][0])/denom;
    const Number theta_bd=(6*parity*g[1][0]+12*pair*g[1][1]-2*pair*g[0][0]*theta_meridian*q_angle)/denom;
    const Number theta_dd=(-36*g[0][0]+54*parity*g[0][1]+36*pair*g[0][2]
        -2*g[0][0]*square(q_angle)/denom)/denom;
    const Number h_b=3*a[0]+2*s*a[1],len_sq=1+s*square_s*v*square(a[0]);
    const Number n_b=-h_b*theta_angle+3*s*focal*a[0]*theta_meridian;
    const Number n_base=-s*a[0]*theta_angle,n_rad=n_base+axial*n_b,n_ax=n_base-s*n_b;
    const Number norm_sq=len_sq*square(theta_angle)+9*square_s*focal*square(a[0])+axial*v*square_s*square(n_b);
    const Number gap=1-3*v*g[0][0]+q_sq*(v*g[0][0]-3);
    const Number sine_triple=1-3*q_sq+focal*g[0][0]*(3-q_sq);
    if(!positive(gap)||!positive(norm_sq)) throw Unresolved{};
    const Number metric_bb=1+square_s*axial*v*(focal*square(theta_meridian)+square(h_b)/len_sq);
    const Number metric_bd=s*theta_meridian*theta_angle+3*square_s*h_b*a[0]/len_sq;
    const Number metric_dd=square(theta_angle)+9*square_s*focal*square(a[0])/len_sq;
    const Number second_bb=-n_base-square_s*axial*pair*square(theta_meridian)*n_rad
        -3*s*focal*a[0]*(2*axial*theta_meridian+theta_bb)
        +(-s*h_b+2*axial*(3*a[0]+s*(7*a[1]+2*s*a[2])))*theta_angle;
    const Number second_bd=-s*v*theta_meridian*theta_angle*n_rad
        -3*a[0]*(theta_angle+s*theta_bd)+3*h_b*theta_angle;
    const Number second_dd=-square(theta_angle)*n_rad-3*focal*a[0]*theta_dd-9*a[0]*theta_angle;
    const Number scale_sq=len_sq/norm_sq;
    const Number orbit=scale_sq*s*(3*v*square(n_rad)+18*v*n_rad*a[0]*sine_triple/gap
        +9*square(a[0])*(9*square(denom)*denom/square(gap)-3*focal));
    const Number form_scale=1/root(len_sq*norm_sq);
    return {metric_bb/len_sq,metric_dd/len_sq,metric_bd/len_sq,
        form_scale*second_bb,form_scale*second_dd,form_scale*second_bd,gap,a[0],orbit,s*v*scale_sq*square(n_ax)};
}

struct Enclosures {
    const Profiles profiles;
    std::map<std::pair<int,int>,Radial> radials;
    std::map<std::pair<int,int>,Angular> angles;

    explicit Enclosures(const Model& model):profiles(model){}

    Forms<Binary> cell(int radial_depth,int radial_index,int angle_depth,int angle_index){
        const auto radial_key=std::make_pair(radial_depth,radial_index);
        const auto angle_key=std::make_pair(angle_depth,angle_index);
        auto rp=radials.find(radial_key);
        if(rp==radials.end()) rp=radials.emplace(radial_key,profiles.radial(Cell(radial_depth,radial_index),3)).first;
        auto ap=angles.find(angle_key);
        if(ap==angles.end()) ap=angles.emplace(angle_key,profiles.angular(Cell(angle_depth,angle_index))).first;
        const auto& rad=rp->second;
        const auto& ang=ap->second;
        Binary s(rad.s),v(ang.cell.box),sm(rad.center),vm(ang.cell.middle);
        s=intersect(s,Binary(0,1));v=intersect(v,Binary(0,1));
        FullTensor jets{},points{};
        const auto sr=full(rad.height),sc=full(rad.height_center);
        for(size_t index=0;index<rad.gates.size();++index){
            const auto radial=full(rad.gates[index]),angular=full(ang.basis[index]);
            const auto radial_center=full(rad.gates_center[index]),angular_center=full(ang.centers[index]);
            for(int ds=0;ds<=3;++ds)for(int dv=0;ds+dv<=3;++dv){
                jets[ds][dv]=jets[ds][dv]+radial[ds]*angular[dv];
                if(ds+dv<=2) points[ds][dv]=points[ds][dv]+radial_center[ds]*angular_center[dv];
            }
        }
        const Binary delta_s=s-sm,delta_v=v-vm;
        std::array<First,3> height;
        std::array<std::array<First,3>,3> harmonics{};
        for(int ds=0;ds<=2;++ds){
            height[ds]={intersect(sr[ds],sc[ds]+delta_s*sr[ds+1]),sr[ds+1],0};
            for(int dv=0;ds+dv<=2;++dv)
                harmonics[ds][dv]={intersect(jets[ds][dv],points[ds][dv]+delta_s*jets[ds+1][dv]+delta_v*jets[ds][dv+1]),
                    jets[ds+1][dv],jets[ds][dv+1]};
        }
        const auto box=forms(First(s,1,0),First(v,0,1),height,harmonics);
        const auto point=forms(sm,vm,sc,points);
        auto tight=[&](First entry,Binary center){return intersect(entry.value,center+delta_s*entry.radial+delta_v*entry.angular);};
        const Binary cross=root((1-s)*v*(1-v));
        return {tight(box.metric_meridian,point.metric_meridian),tight(box.metric_angle,point.metric_angle),cross*tight(box.metric_mixed,point.metric_mixed),
            root(s*v)*tight(box.second_meridian,point.second_meridian),root(s*v)*tight(box.second_angle,point.second_angle),
            root(s*(1-s)*(1-v))*tight(box.second_mixed,point.second_mixed),tight(box.gap,point.gap),tight(box.height,point.height),
            tight(box.orbit_squared,point.orbit_squared),tight(box.axial_squared,point.axial_squared)};
    }
};

bool positive_form(Binary meridian,Binary angle,Binary mixed){
    return positive(meridian)&&positive(angle)&&positive(meridian*angle-square(mixed));
}

void calibrate(){
    FullJet height{1,0,0,0};
    FullTensor shift{};
    const auto result=forms(Binary(1),Binary(1),height,shift);
    auto check=[](Binary value,Binary expected){
        const auto error=value-expected;
        if(error.lo>0||error.hi<0||(Binary(error.hi)-Binary(error.lo)).hi>0x1p-35) throw NotEstablished("Axial focal calibration failed");
    };
    check(result.metric_meridian,Binary(1)/2);
    check(result.metric_angle,Binary(1)/2);
    check(result.second_meridian,-1);
    check(result.second_angle,-4);
    check(result.orbit_squared,66);
    check(result.axial_squared,4);
    std::cout<<"chamber axial focal calibration passed\n";
}

static int checked_main(int argc,char** argv) {
    rounding();
    if(argc==2 && std::string(argv[1])=="calibrate"){calibrate();return 0;}
    if(argc!=7) throw std::runtime_error("Invalid arguments");
    const int section=decimal_natural(argv[1]),speed=decimal_natural(argv[2]),orbit=decimal_natural(argv[3]);
    const int begin=decimal_natural(argv[4]),end=decimal_natural(argv[5]),maxdepth=decimal_natural(argv[6]);
    if(section<=0||speed<=0||orbit<=0||section>4096||speed>4096||orbit>4096||begin<0||end>64||begin>=end||maxdepth>30||maxdepth<6) throw std::runtime_error("Invalid arguments");
    const Model model(BASE_MODEL);
    Enclosures enclosures(model);
    long leaves=0,attempts=0;
    int deepest=0;
    auto cover=[&](auto&& self,int rd,int ri,int ad,int ai)->void{
        ++attempts;
        try {
            const auto result=enclosures.cell(rd,ri,ad,ai);
            bool pass=positive(result.gap)&&positive(result.height)&&result.orbit_squared.hi<orbit*orbit&&result.axial_squared.hi<orbit*orbit;
            for(int sign:{-1,1}) pass=pass&&positive_form(section*result.metric_meridian+sign*result.second_meridian,
                section*result.metric_angle+sign*result.second_angle,section*result.metric_mixed+sign*result.second_mixed);
            pass=pass&&positive_form(speed*speed-result.metric_meridian,speed*speed-result.metric_angle,-result.metric_mixed);
            if(pass){++leaves;deepest=std::max(deepest,rd+ad);return;}
        } catch(const Unresolved&) {}
        if(rd+ad>=maxdepth){std::cerr<<"Unresolved chamber "<<rd<<' '<<ri<<' '<<ad<<' '<<ai<<'\n';throw Unresolved{};}
        if(rd<=ad+1){self(self,rd+1,2*ri,ad,ai);self(self,rd+1,2*ri+1,ad,ai);}
        else {self(self,rd,ri,ad+1,2*ai);self(self,rd,ri,ad+1,2*ai+1);}
    };
    for(int index=begin;index<end;++index){
        leaves=attempts=deepest=0;
        cover(cover,6,index,0,0);
        std::cout << index << ' ' << leaves << ' ' << attempts << ' ' << deepest << std::endl;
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
