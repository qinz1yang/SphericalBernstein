#include <iostream>
#include <chrono>
#include "atlas.hpp"
#include "fast-table.hpp"
#include "decimal.hpp"

namespace fast_geometry {
inline Box positive_potential(const Fields& form, Box wall, bool left) {
    const auto axial=form[1].val()-(left?0.25:0.);
    const auto angular=form[2].val()-(left?0.:0.5);
    const auto mixed=form[3].val(), first=form[4].val(), second=form[5].val();
    const auto determinant=axial*angular-wall*square(mixed);
    if(axial.lo<=0 || determinant.lo<=0) throw Unresolved{};
    return form[6].val()+(angular*square(first)+wall*(axial*square(second)-2*mixed*first*second))/determinant;
}

struct Tail {
    Source& source;
    bool left, cropped;
    int visits=0, passed=0, skipped=0, deepest=0;
    double maximum=-INFINITY;
    Box cutoff,allowed;
    Tail(Source& input,bool is_left,bool on_ray):source(input),left(is_left),cropped(on_ray),cutoff(left?square(left_q)/(1+square(left_q)):energy_interval::ratio(256,257)),
        allowed(left?::Box(robin_exponent)*((3-5*square(left_q))/(left_q*root(slab+square(left_q)))-robin_exponent)/::Box(4) : ::Box(9)) {}
    void visit(::Box radial,::Box wall,int depth) {
        ++visits;
        try {
            const auto fields=source.enclose(radial,wall,energy_interval::midpoint(radial),energy_interval::midpoint(wall)).second;
            const auto target=fields[0].val();
            if(cropped && !left && radial.lo<energy_interval::ratio(1,1024).hi && target.lo<=cutoff.hi) throw Unresolved{};
            if(left?target.lo>cutoff.hi:target.hi<cutoff.lo) { ++skipped; return; }
            if(left?radial.lo==energy_interval::ratio(1,2).lo : radial.hi==energy_interval::ratio(1,32).hi) throw Unresolved{};
            const Box potential=positive_potential(fields,Box(wall),left);
            if(potential.hi<=allowed.lo) {
                maximum=std::max(maximum,potential.hi);
                ++passed;
                deepest=std::max(deepest,depth);
                return;
            }
        } catch(const Unresolved&) {}
        if(depth>=34 || visits>200000) throw std::runtime_error("Tail subdivision limit");
        const bool split_r=depth%2==0;
        const auto coord=split_r?radial:wall, center=energy_interval::midpoint(coord);
        const ::Box low(coord.lo,center.hi),high(center.lo,coord.hi);
        visit(split_r?low:radial,split_r?wall:low,depth+1);
        visit(split_r?high:radial,split_r?wall:high,depth+1);
    }
};

// A mode whose cover leaves out a strip of the source rectangle [0,1] x [0,1/4] first shows, on the same input,
// that every target in that strip lies strictly above (or below) the targets it tests, so that none of them has a
// preimage there.
struct Omitted {
    Source& source;
    Box bound;
    bool above;
    int visits=0;
    void visit(::Box radial,::Box wall,int depth) {
        if(++visits>500000 || depth>48) throw std::runtime_error("Omitted source strip not separated from the tested targets");
        try {
            const auto target=source.enclose(radial,wall,energy_interval::midpoint(radial),energy_interval::midpoint(wall)).second[0].val();
            if(above?target.lo>bound.hi:target.hi<bound.lo) return;
        } catch(const Unresolved&) {}
        const bool split_r=depth%2==0 || (radial.lo==0 && radial.hi>energy_interval::ratio(1,1L<<24).hi);
        const auto coordinate=split_r?radial:wall,mid=energy_interval::midpoint(coordinate);
        const ::Box low(coordinate.lo,mid.hi),high(mid.lo,coordinate.hi);
        visit(split_r?low:radial,split_r?wall:low,depth+1);
        visit(split_r?high:radial,split_r?wall:high,depth+1);
    }
    // The radial strip [first/denominator, last/denominator] with all walls [0,1/4].
    void cover(long first,long last,long denominator) {
        for(long row=first;row<last;++row) for(int col=0;col<8;++col)
            visit(energy_interval::hull(energy_interval::ratio(row,denominator),energy_interval::ratio(row+1,denominator)),
                  energy_interval::hull(energy_interval::ratio(col,32),energy_interval::ratio(col+1,32)),0);
        std::cerr<<"omitted strip separated in "<<visits<<" boxes\n";
    }
};

// The corrected atlas covers r>=1/1024; its targets lie in the compact window q<=16, below 256/257.
inline void crop(Source& source) {
    Omitted strip{source,Box(energy_interval::ratio(256,257)),true};
    strip.cover(0,1,1024);
}

struct Global {
    Source& source;
    int visits=0,leaves=0;
    double descent=INFINITY,form_norm=0;
    void visit(::Box radial,::Box wall,int depth) {
        if(++visits>500000 || depth>48) {
            std::cerr<<"Unresolved global box "<<std::hexfloat<<Box(radial).lo<<' '<<Box(radial).hi<<' '<<Box(wall).lo<<' '<<Box(wall).hi<<'\n';
            throw std::runtime_error("Global cover limit");
        }
        try {
            const auto fields=source.enclose(radial,wall,energy_interval::midpoint(radial),energy_interval::midpoint(wall)).second;
            const double rate=-fields[0].term[1][0].hi;
            const auto sine=root(Box(wall));
            const double mixed=magnitude(sine*fields[3].val()),axial_linear=magnitude(fields[4].val()),angular_linear=magnitude(sine*fields[5].val());
            const Box first=Box(magnitude(fields[1].val()))+mixed+axial_linear;
            const Box second=Box(magnitude(fields[2].val()))+mixed+angular_linear;
            const Box third=Box(magnitude(fields[6].val()))+axial_linear+angular_linear;
            const auto bound=std::max({first.hi,second.hi,third.hi});
            if(rate>=0x1p-10 && bound<0x1p12) {
                descent=std::min(descent,rate);
                form_norm=std::max(form_norm,bound);
                ++leaves;
                return;
            }
        } catch(const Unresolved&) {}
        const bool split_r=depth%2==0 || (radial.lo==0 && radial.hi>energy_interval::ratio(1,1L<<24).hi);
        const auto coordinate=split_r?radial:wall,mid=energy_interval::midpoint(coordinate);
        const ::Box low(coordinate.lo,mid.hi),high(mid.lo,coordinate.hi);
        visit(split_r?low:radial,split_r?wall:low,depth+1);
        visit(split_r?high:radial,split_r?wall:high,depth+1);
    }
};
}

int main(int argc,char** argv) {
    using namespace energy_interval;
    try {
        if(argc<2) throw std::runtime_error("point|left|right");
        rounding();
        if(argc<5) throw std::runtime_error("Expected low high denominator mode");
        const long low=decimal_natural(argv[1]), high=decimal_natural(argv[2]), denominator=decimal_natural(argv[3]);
        if(low<0 || high<low || high>denominator || denominator<=0) throw std::runtime_error("Invalid slab");
        fast_geometry::slab=hull(ratio(low,denominator),ratio(high,denominator));
        fast_geometry::reference_d=midpoint(fast_geometry::slab);
        {
            // The left cut and the tail exponent are fixed by the upper endpoint d_+ of the slab,
            // as leftCut and tailExponent in lean/Cartan/Defs.lean.
            mpq_class upper{mpz_class(high),mpz_class(denominator)};
            upper.canonicalize();
            fast_geometry::left_q=upper<=mpq_class(1,16)?ratio(11,50):ratio(1,8);
            fast_geometry::robin_exponent=upper<=mpq_class(1,512)?4:(upper<=mpq_class(1,16)?8:12);
        }
        argc-=3; argv+=3;
        {
            std::string name=argv[1];
            if(name.rfind("ray-",0)==0) name=name.substr(4);
            if(name.rfind("spectral-",0)==0) name=name.substr(9);
            const char* sign=std::getenv("INDUCED_SHIFT");
            if((name=="branch" || name=="left" || name=="right") && (!sign || std::string(sign)!="minus"))
                throw std::runtime_error("The branch and tail checks require INDUCED_SHIFT=minus");
        }
        const auto start=std::chrono::steady_clock::now();
        const Data data("inputs/fine-4.model","inputs/d-0.model");
        std::string mode=argv[1];
        const bool ray=mode.rfind("ray-",0)==0;
        if(ray) mode=mode.substr(4);
        fast_geometry::check_metric=mode=="branch";
        const bool spectral=mode.rfind("spectral-",0)==0;
        if(spectral) mode=mode.substr(9);
        const char* jets=spectral?std::getenv("PROFILE_JETS"):nullptr;
        if(spectral && !jets) throw std::runtime_error("Missing PROFILE_JETS");
        fast_geometry::Source source(data,mode=="atlas" || mode=="tables"?5:4,ray,jets);
        fast_geometry::check_metric=mode=="branch";
        const auto tolerance=[](const char* word) {
            const double value=hexadecimal_double(word);
            if(!(value>0)) throw std::runtime_error("Atlas tolerance must be positive");
            return value;
        };
        if(std::feclearexcept(FE_ALL_EXCEPT)) return 1;
        if(mode=="tables" && (argc==5 || argc==7)) {
            const int steps=decimal_natural(argv[3]);
            if(steps<1 || steps>128 || (steps&(steps-1))) throw std::runtime_error("Invalid subdivisions");
            const int rows=argc==7?decimal_natural(argv[5]):192,columns=argc==7?decimal_natural(argv[6]):40;
            if(rows<2 || rows>4096 || columns<2 || columns>256) throw std::runtime_error("Invalid mesh");
            const double accuracy=tolerance(argv[2]);
            if(ray || spectral) fast_geometry::crop(source);
            const fast_geometry::Atlas atlas(source,accuracy,ray || spectral);
            fast_table::Grid(atlas,steps,rows,columns).tables(argv[4],std::string(argv[4])=="direct");
            std::cout<<"certified tables patches "<<atlas.size()<<" steps "<<steps<<" rows "<<rows<<" columns "<<columns<<'\n';
        } else if(mode=="atlas" && argc==3) {
            const double accuracy=tolerance(argv[2]);
            if(ray || spectral) fast_geometry::crop(source);
            const fast_geometry::Atlas atlas(source,accuracy,ray || spectral);
            const auto values=atlas.evaluate(Binary(ratio(1,2)),Binary(ratio(1,8)));
            std::cout<<"patches "<<atlas.size()<<" sample_K11 "<<std::hexfloat<<values[0].lo<<' '<<values[0].hi<<'\n';
        } else if(mode=="point" && argc==6) {
            const long radial_top=decimal_natural(argv[2]),radial_bottom=decimal_natural(argv[3]);
            const long wall_top=decimal_natural(argv[4]),wall_bottom=decimal_natural(argv[5]);
            // The chart of the covers: radial coordinate in [0,1], wall coordinate w = sin^2(pi/6 - z) in [0,1/4].
            if(radial_bottom<=0 || wall_bottom<=0 || radial_top>radial_bottom || 4*wall_top>wall_bottom)
                throw std::runtime_error("Point outside the chart [0,1] x [0,1/4]");
            const ::Box radial=ratio(radial_top,radial_bottom),wall=ratio(wall_top,wall_bottom);
            const auto form=source.enclose(radial,wall,midpoint(radial),midpoint(wall)).second;
            for(int field=0;field<7;++field) {
                const auto value=form[field].val()*(field==3 || field==5?root(Binary(wall)):Binary(1));
                std::cout<<field<<' '<<std::hexfloat<<value.lo<<' '<<value.hi<<'\n';
            }
        } else if(mode=="branch" && argc==2) {
            fast_geometry::Global proof{source};
            for(int row=0;row<32;++row) for(int col=0;col<16;++col)
                proof.visit(hull(ratio(row,32),ratio(row+1,32)),hull(ratio(col,64),ratio(col+1,64)),0);
            std::cout<<"covered source visits "<<proof.visits<<" leaves "<<proof.leaves<<" min_descent "<<std::hexfloat<<proof.descent
                <<" max_form_norm "<<proof.form_norm<<'\n';
        } else if((mode=="left" || mode=="right") && argc==2) {
            const bool left=mode=="left";
            fast_geometry::Tail cover(source,left,ray || spectral);
            // The cover below starts at r=1/2 (left) or ends at r=1/32 (right).
            fast_geometry::Omitted strip{source,cover.cutoff,left};
            if(left) strip.cover(0,16,32); else strip.cover(1,32,32);
            for(int row=0;row<16;++row) for(int col=0;col<8;++col) {
                const auto radial=hull(ratio((left?16:0)+row,left?32:512),ratio((left?16:0)+row+1,left?32:512));
                const auto wall=hull(ratio(col,32),ratio(col+1,32));
                cover.visit(radial,wall,0);
            }
            std::cout<<"covered "<<mode<<" visits "<<cover.visits<<" positive "<<cover.passed<<" separated "<<cover.skipped
                <<" maximum "<<std::hexfloat<<cover.maximum<<" allowed_lower "<<cover.allowed.lo<<'\n';
        } else throw std::runtime_error("Invalid mode or arguments");
        if(std::fetestexcept(FE_INVALID|FE_DIVBYZERO|FE_OVERFLOW)) throw std::runtime_error("Nonfinite arithmetic");
        std::cerr<<"seconds "<<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<<'\n';
    } catch(const Unresolved&) { std::cerr<<"Unresolved arithmetic\n"; return 1; }
    catch(const std::exception& error) { std::cerr<<error.what()<<'\n'; return 1; }
}
