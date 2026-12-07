#include <csignal>
#include "axial.hpp"
#include "decimal.hpp"
#include "centered.hpp"
#include <iostream>
#include <map>
#include <memory>

using Vector=std::array<Binary,4>;
constexpr long unit=1L<<24;

struct Range {
    long low,high;
    bool contains(Range other) const {return low<=other.low&&high>=other.high;}
    Range joined(Range other) const {return {std::min(low,other.low),std::max(high,other.high)};}
    long width() const {return high-low;}
    Interval exact() const {
        return {mpz_class(low)<<(Interval::bits-24),mpz_class(high)<<(Interval::bits-24)};
    }
    std::pair<long,long> key() const {return {low,high};}
};

template<class Function>
Interval monotone(const Interval& input, Function value){
    return Interval::hull(value(Interval(input.lo,input.lo)),value(Interval(input.hi,input.hi)));
}

Interval sine_half(Interval tangent){return 2*tangent/(1+square(tangent));}
Interval cosine_half(Interval tangent){return (1-square(tangent))/(1+square(tangent));}

Cell centered_cell(Interval input){
    Cell cell(input);
    const mpz_class middle=(input.lo+input.hi)/2;
    cell.middle={middle,middle};
    return cell;
}

struct Meridian {
    Binary radius,axial,s,center,height,height_s,height_center;
    std::vector<BinaryJet> rows,centers;
};

struct Azimuth {
    Binary cosine,sine,w,cubic_cos,v,center;
    std::vector<BinaryJet> rows,centers;
};

struct Section {
    Vector image,source,normal;
};

struct Evaluator {
    const Profiles profiles;
    const Interval half_angle=2-root(Interval(3));
    std::map<std::pair<long,long>,Meridian> meridians;
    std::map<std::pair<long,long>,Azimuth> azimuths;

    explicit Evaluator(const Model& model):profiles(model){}

    const Meridian& meridian(Range range){
        auto found=meridians.find(range.key());
        if(found!=meridians.end()) return found->second;
        const auto arg=range.exact();
        const Interval radius=Interval::intersect(monotone(arg,sine_half),Interval::hull(0,1));
        const Interval axial=Interval::intersect(monotone(-arg,[](Interval value){return cosine_half(-value);}),Interval::hull(0,1));
        const Interval squared=Interval::intersect(square(radius),Interval::hull(0,1));
        const Radial rad=profiles.radial(centered_cell(Profiles::map_range(squared,profiles.model.tau)),2);
        const Binary s=intersect(Binary(squared),Binary(0,1)),sm(rad.center);
        const Binary h=intersect(Binary(rad.height[0]),Binary(rad.height_center[0])+(s-sm)*Binary(rad.height[1]));
        Meridian out{intersect(Binary(radius),Binary(0,1)),intersect(Binary(axial),Binary(0,1)),s,sm,h,Binary(rad.height[1]),Binary(rad.height_center[0]),{}, {}};
        for(size_t index=0;index<rad.gates.size();++index){out.rows.push_back(convert(rad.gates[index]));out.centers.push_back(convert(rad.gates_center[index]));}
        return meridians.emplace(range.key(),std::move(out)).first->second;
    }

    const Azimuth& azimuth(Range range){
        auto found=azimuths.find(range.key());
        if(found!=azimuths.end()) return found->second;
        const Interval arg=range.exact();
        const Interval cosine=monotone(Interval(-arg.abs_upper(),-arg.abs_lower()),[&](Interval point){return cosine_half(half_angle*point);});
        const Interval sine=monotone(arg,[&](Interval point){return sine_half(half_angle*point);});
        const Interval w=Interval::intersect(monotone(arg,[&](Interval point){const Interval value=sine_half(half_angle*point);return value*(3-4*square(value));}),Interval::hull(-1,1));
        const Interval squared=Interval::intersect(square(w),Interval::hull(0,1));
        const Angular ang=profiles.angular(centered_cell(squared));
        const Binary v=intersect(Binary(squared),Binary(0,1));
        Azimuth out{Binary(cosine),Binary(sine),intersect(Binary(w),Binary(-1,1)),root(1-v),v,Binary(ang.cell.middle),{}, {}};
        for(size_t index=0;index<ang.basis.size();++index){out.rows.push_back(convert(ang.basis[index]));out.centers.push_back(convert(ang.centers[index]));}
        return azimuths.emplace(range.key(),std::move(out)).first->second;
    }

    Section evaluate(Range radial,Range angular){
        const Meridian& rad=meridian(radial);
        const Azimuth& ang=azimuth(angular);
        Binary shift,shift_s,shift_v,shift_center;
        for(size_t index=0;index<rad.rows.size();++index){
            shift=shift+rad.rows[index][0]*ang.rows[index][0];
            shift_s=shift_s+rad.rows[index][1]*ang.rows[index][0];
            shift_v=shift_v+rad.rows[index][0]*ang.rows[index][1];
            shift_center=shift_center+rad.centers[index][0]*ang.centers[index][0];
        }
        shift=intersect(shift,shift_center+(rad.s-rad.center)*shift_s+(ang.v-ang.center)*shift_v);
        const Binary turn=ang.w*ang.cubic_cos*shift;
        const Binary denom=1+square(turn),angle_scale=1/root(denom);
        const Binary physical_cos=angle_scale*(ang.cosine-ang.sine*turn);
        const Binary physical_sin=angle_scale*(ang.sine+ang.cosine*turn);
        const Binary lift=rad.radius*rad.s*ang.w*rad.height;
        const Binary scale=1/root(1+square(lift));
        const Binary theta_d=1+(3*(1-2*ang.v)*shift+6*ang.v*(1-ang.v)*shift_v)/denom;
        const Binary theta_b=2*shift_s/denom;
        const Binary height_b=3*rad.height+2*rad.s*rad.height_s;
        const Binary normal_beta=-height_b*theta_d+3*rad.s*(1-ang.v)*rad.height*theta_b;
        const Binary normal_base=-rad.s*rad.height*theta_d;
        const Binary normal_r=rad.s*ang.w*(normal_base+(1-rad.s)*normal_beta);
        const Binary normal_z=rad.radius*ang.w*(normal_base-rad.s*normal_beta)*rad.axial;
        const Binary normal_angle=-3*rad.s*ang.cubic_cos*rad.height;
        Section section{{scale*rad.radius*physical_cos,scale*rad.radius*physical_sin,scale*rad.axial,scale*lift},
            {rad.radius*ang.cosine,rad.radius*ang.sine,rad.axial,0},{}};
        section.normal.fill(Binary(-1,1));
        try {
            const Binary inv_norm=1/root(square(normal_r)+square(normal_z)+square(normal_angle)+square(theta_d));
            section.normal={inv_norm*(normal_r*physical_cos-normal_angle*physical_sin),
                inv_norm*(normal_r*physical_sin+normal_angle*physical_cos),inv_norm*normal_z,inv_norm*theta_d};
        }catch(const Unresolved&){}
        for(auto& coordinate:section.image) coordinate=intersect(coordinate,Binary(-1,1));
        for(auto& coordinate:section.normal) coordinate=intersect(coordinate,Binary(-1,1));
        return section;
    }
};

Binary distance_squared(const Vector& first,const Vector& second){
    Binary distance;
    for(size_t slot=0;slot<4;++slot) distance=distance+square(first[slot]-second[slot]);
    return distance;
}

struct Patch {
    Evaluator& evaluator;
    Range radius,angle;
    int depth;
    Section values;
    std::array<std::unique_ptr<Patch>,2> children;

    Patch(Evaluator& evaluator,Range radius,Range angle,int depth,const Section* parent=nullptr)
        :evaluator(evaluator),radius(radius),angle(angle),depth(depth),values(evaluator.evaluate(radius,angle)){
        if(parent)for(size_t slot=0;slot<4;++slot){
            values.image[slot]=intersect(values.image[slot],parent->image[slot]);
            values.normal[slot]=intersect(values.normal[slot],parent->normal[slot]);
            values.source[slot]=intersect(values.source[slot],parent->source[slot]);
        }
    }

    void split(){
        if(children[0]) return;
        const bool radial=depth%2==0;
        const Range axis=radial?radius:angle;
        const long middle=(axis.low+axis.high)/2;
        if(middle==axis.low || middle==axis.high) {std::cerr<<"Pair coordinate exhausted\n";throw Unresolved{};}
        const std::array<Range,2> halves={Range{axis.low,middle},Range{middle,axis.high}};
        for(int side=0;side<2;++side)children[side]=std::make_unique<Patch>(evaluator,radial?halves[side]:radius,radial?angle:halves[side],depth+1,&values);
    }
};

struct Cover {
    static constexpr int curvature=PAIR_CURVATURE,speed=7;
    const Binary near_reference=square(Binary(2)/(curvature*speed));
    const Binary near_image=square(Binary(2)/curvature);
    const Binary far=square(Binary(2)/49);
    Evaluator& evaluator;
    std::map<std::array<long,4>,Vector> hulls;
    long far_count=0,near_count=0,endpoint_count=0;
    int deepest=0;

    explicit Cover(Evaluator& evaluator):evaluator(evaluator){}

    bool hull_near(const Patch& first,const Patch& second){
        const Range radius=first.radius.joined(second.radius);
        const Range angle=first.angle.joined(second.angle);
        if(radius.width()>unit/16 || (radius.high>unit/16 && angle.width()>unit/3)) return false;
        constexpr long grid=unit/512;
        auto floor=[=](long value){return value>=0?value/grid:-((-value+grid-1)/grid);};
        const std::array<long,4> key={floor(radius.low),-floor(-radius.high),floor(angle.low),-floor(-angle.high)};
        auto found=hulls.find(key);
        if(found==hulls.end()){
            if(hulls.size()>=100000) hulls.clear();
            Section box=evaluator.evaluate({key[0]*grid,key[1]*grid},{key[2]*grid,key[3]*grid});
            found=hulls.emplace(key,box.image).first;
        }
        return distance_squared(first.values.image,found->second).hi<near_image.lo;
    }

    void visit(Patch& first,Patch& second){
        const int depth=first.depth+second.depth;
        deepest=std::max(deepest,depth);
        const Binary separation=distance_squared(first.values.image,second.values.image);
        if(separation.lo>far.hi){++far_count;return;}
        if(distance_squared(first.values.source,second.values.source).hi<near_reference.lo){++near_count;return;}
        if(separation.lo>0){
            Binary projection;
            for(size_t slot=0;slot<4;++slot) projection=projection+first.values.normal[slot]*(second.values.image[slot]-first.values.image[slot]);
            if((49*separation).lo>(2*Binary(std::max(-projection.lo,projection.hi))).hi){++endpoint_count;return;}
        }
        if(depth>=19 && hull_near(first,second)){++near_count;return;}
        if(depth>=50){
            std::cerr<<"Unresolved pair "<<first.radius.low<<' '<<first.angle.low<<' '<<second.radius.low<<' '<<second.angle.low<<'\n';
            throw Unresolved{};
        }
        if(first.depth<=second.depth){first.split();for(auto& child:first.children)visit(*child,second);}
        else {second.split();for(auto& child:second.children)visit(first,*child);}
    }
};

static int checked_main(int argc,char** argv) {
    const bool calibration=argc==2 && std::string(argv[1])=="calibrate";
    if(!calibration && argc!=3) throw std::runtime_error("Invalid arguments");
    const int begin=calibration?0:decimal_natural(argv[1]),end=calibration?1:decimal_natural(argv[2]);
    if(begin<0||end>16||begin>=end) throw std::runtime_error("Invalid arguments");
    rounding();
    const Model model(BASE_MODEL);
    Evaluator evaluator(model);
    if(calibration){
        auto compare=[](const Vector& computed,const Vector& expected){
            for(size_t slot=0;slot<4;++slot){
                const Binary error=computed[slot]-expected[slot];
                if(error.lo>0||error.hi<0||(Binary(error.hi)-Binary(error.lo)).hi>0x1p-20){
                    std::cerr<<"Failing endpoint component "<<slot<<' '<<std::hexfloat<<error.lo<<' '<<error.hi<<'\n';
                    throw NotEstablished("Section endpoint calibration failed");
                }
            }
        };
        const Section binding=evaluator.evaluate({0,0},{-unit,unit});
        compare(binding.image,{0,0,1,0});
        compare(binding.normal,{0,0,0,1});
        Interval height;
        for(const Interval& coefficient:model.height) height=height+coefficient;
        if(!(2*height.lo>(mpz_class(3)<<Interval::bits))) throw NotEstablished("Endpoint height above 3/2 not established");
        const Binary scale=1/root(1+square(Binary(height)));
        const Binary cosine=root(Binary(3))/2;
        for(int sign:{-1,1}){
            const Binary lift=sign*Binary(height),sine=Binary(sign)/2;
            const Section focal=evaluator.evaluate({unit,unit},{sign*unit,sign*unit});
            compare(focal.image,{cosine*scale,sine*scale,0,lift*scale});
            compare(focal.normal,{-lift*cosine*scale,-lift*sine*scale,0,scale});
        }
        std::cout<<"pair binding and signed focal calibrations passed\n";
        return 0;
    }
    Patch target(evaluator,{0,unit},{-unit,unit},0);
    for(int strip=begin;strip<end;++strip){
        Patch anchor(evaluator,{strip*unit/16,(strip+1)*unit/16},{0,unit},4);
        Cover cover(evaluator);
        cover.visit(anchor,target);
        std::cout<<strip<<' '<<cover.far_count<<' '<<cover.near_count<<' '<<cover.endpoint_count<<' '<<cover.deepest<<std::endl;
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
