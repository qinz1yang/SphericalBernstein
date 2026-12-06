#include "cert_disk.hpp"
#include "native_mass.hpp"
#include "decimal.hpp"
#include <iostream>
#include <string>
#include <map>

namespace disk {
using Series=Poly;
inline int order;
#include "cert_formula.inc"

inline Box middle(Box value){mpz_class point=(value.lo+value.hi)>>1;return {point,point};}
inline Poly variable(Box box,int axis){
    Box center=middle(box);
    mpz_class half=(box-center).abs_upper();
    mpz_class size=2*half;
    if(size==0) throw Unresolved{};
    radii[0][axis]=Box(size,size);
    for(int level=1;level<=4;++level)radii[level][axis]=7*radii[level-1][axis]/Box(8);
    if(radii[4][axis].lo<half) throw Unresolved{};
    Poly out=center;
    set_linear(out,axis,size);
    return out;
}
inline Poly horner(const std::vector<Box>& coeff,const Poly& delta){
    Poly result=coeff.back();
    for(int slot=int(coeff.size())-2;slot>=0;--slot)result=result*delta+Poly(coeff[slot]);
    return result;
}
inline std::vector<Poly> profiles(const Inputs& input,const Poly& coord){
    Box center=constant_box(coord);
    Poly delta=coord-Poly(center);
    size_t size=0;
    for(auto& row:input.radial)size=std::max(size,row.size());
    std::vector<std::vector<Box>> basis(size,std::vector<Box>(size));
    basis[0][0]=1; basis[1][0]=2*center-1; basis[1][1]=2;
    for(size_t term=2;term<size;++term)for(size_t power=0;power<=term;++power){
        basis[term][power]=2*(2*center-1)*basis[term-1][power]-basis[term-2][power];
        if(power)basis[term][power]=basis[term][power]+4*basis[term-1][power-1];
    }
    std::vector<Poly> result;
    for(auto& row:input.radial){
        std::vector<Box> coeff(row.size());
        for(size_t term=0;term<row.size();++term)for(size_t power=0;power<=term;++power)
            coeff[power]=coeff[power]+row[term]*basis[term][power];
        result.push_back(horner(coeff,delta));
    }
    return result;
}
using Table=std::array<std::array<Box,(tensor_degree+1)>,(tensor_degree+1)>;
inline Table direct_spline_coeff(const Inputs& input,int row,int col){
    Box radial_center=(input.rows[row+tensor_degree]+input.rows[row+(tensor_degree+1)])/Box(2);
    Box angle_center=(input.cols[col+tensor_degree]+input.cols[col+(tensor_degree+1)])/Box(2);
    Table result{},net{};
    for(int slot=0;slot<=tensor_degree;++slot){
        std::array<Box,(tensor_degree+1)> line;
        for(int rr=0;rr<=tensor_degree;++rr){int idx=row+rr;line[rr]=input.spline[idx<3?idx:3+(idx-3)*(input.nc+tensor_degree)+col+slot];}
        long factorial=1;
        for(int dr=0;dr<=tensor_degree;++dr){
            if(dr)factorial*=dr;
            net[dr][slot]=spline_line(input.rows,row,radial_center,derivative_controls(input.rows,row,line,dr),dr)/Box(factorial);
        }
    }
    for(int dr=0;dr<=tensor_degree;++dr){
        long factorial=1;
        for(int dc=0;dc<=tensor_degree;++dc){
            if(dc)factorial*=dc;
            result[dr][dc]=spline_line(input.cols,col,angle_center,derivative_controls(input.cols,col,net[dr],dc),dc)/Box(factorial);
        }
    }
    return result;
}
inline Table spline_coeff(const Inputs& input,int row,int col){return direct_spline_coeff(input,row,col);}
inline Box interp(Box left,Box right,Box local){return Box::intersect(left+(right-left)*local,Box::hull(left,right));}
struct Cell {
    const Inputs& input;
    int row,col;
    Table coeff=spline_coeff(input,row,col);
    mpz_class upper=0,gradient=0,margin=unit(),stretch=unit(),metric=unit(),radial=unit(),jacobian=unit(),axial=unit();
    mpz_class speed_error=0,speed_gradient=0;
    Box gradient_target,area,energy;
    long leaves=0;
    bool check(Box rr,Box cc,Box target){
        Box left=input.rows[row+tensor_degree],right=input.rows[row+(tensor_degree+1)],bottom=input.cols[col+tensor_degree],top=input.cols[col+(tensor_degree+1)];
        Box sb=Profiles::map_range(interp(left,right,rr),Box(1)/input.tau),vb=interp(bottom,top,cc);
        Poly s=variable(sb,0),v=variable(vb,1);
        auto denom=[&](Box scale){return Poly(scale)+Poly(1-scale)*s;};
        const auto scaled_base=s/denom(input.base.tau);
        auto polys=profiles(input,scaled_base);
        Poly gate=s/denom(input.base.gate),cube=gate*sq(gate),gate_power=cube;
        Poly shift,seed,odd=1,gate_root=power(denom(input.base.gate),-1),seed_power=gate_root*sq(gate_root);
        Poly last=1,angle=1,angular=2*v-1;
        for(int mode=0;mode<=input.base.angular_degree;++mode){
            shift=shift+gate_power*angle*polys[mode];gate_power=gate_power*cube;
            if(mode<12){if(mode)odd=2*angle-odd;seed=seed+seed_power*odd*polys[input.base.angular_degree+2+mode];seed_power=seed_power*cube;}
            Poly next=mode?2*angular*angle-last:angular;
            last=std::move(angle);angle=std::move(next);
        }
        Poly rs=s/denom(input.tau)-Poly((left+right)/Box(2)),va=v-Poly((bottom+top)/Box(2)),spline;
        for(int dr=tensor_degree;dr>=0;--dr)spline=spline*rs+horner({coeff[dr].begin(),coeff[dr].end()},va);
        Poly scale=power(denom(input.gate),-1),correction=seed+scale*sq(scale)*spline;
        order=7;
        Box weight=root(sb*vb);
        Box domain[]={sb,vb,target/Box(weight.hi,weight.hi)};
        auto result=curvature(s,v,graph_chart(s,v,polys[input.base.angular_degree+1],shift,correction),domain);
        mpz_class trace=(root(sb*vb)*result.factor).abs_upper();
        if(gradient_target.lo>0 && result.induced_gradient.hi>gradient_target.lo)return false;
        if(std::getenv("DIAG"))std::cerr<<"trace numerator "<<trace<<'\n';
        if(trace>target.lo || result.margin.lo<=0||result.stretch.lo<=0||result.radial.lo<=0||result.jacobian.lo<=0||result.metric.lo<=0||result.axial.lo<=0)return false;
        upper=std::max(upper,trace);gradient=std::max(gradient,result.induced_gradient.hi);
        margin=std::min(margin,result.margin.lo);stretch=std::min(stretch,result.stretch.lo);metric=std::min(metric,result.metric.lo);
        radial=std::min(radial,result.radial.lo);jacobian=std::min(jacobian,result.jacobian.lo);axial=std::min(axial,result.axial.lo);
        speed_error=std::max(speed_error,(result.stretch-1).abs_upper());
        speed_gradient=std::max(speed_gradient,result.speed_gradient.hi);
        auto native_s=[&](const mpz_class& spot){return Profiles::map_range(interp(left,right,Box(spot,spot)),Box(1)/input.tau);};
        auto native_v=[&](const mpz_class& spot){return interp(bottom,top,Box(spot,spot));};
        const Box sl=native_s(rr.lo),sr=native_s(rr.hi),vl=native_v(cc.lo),vr=native_v(cc.hi);
        if(result.measure.lo<=0)return false;
        Box mass=native_mass(sl,sr,vl,vr,true)*result.measure*square(result.factor);
        if(!mass_resolved(mass,sl,sr,vl,vr))return false;
        area=area+native_mass(sl,sr,vl,vr,false)*result.measure;
        energy=energy+mass;
        ++leaves;return true;
    }
    void cover(Box rr,Box cc,Box target,int depth,int limit){
        try{if(check(rr,cc,target))return;}catch(Unresolved&){}
        if(depth==limit)throw Unresolved{};
        bool angle=depth%2;
        Box whole=angle?cc:rr,mid=middle(whole);
        for(Box half:{Box(whole.lo,mid.lo),Box(mid.hi,whole.hi)})cover(angle?rr:half,angle?half:cc,target,depth+1,limit);
    }
};
}
int main(int argc,char** argv){try{
    if(argc!=8 && argc!=9)throw std::runtime_error("Expected inclusive first/last row and column, rational trace target, depth, bits, optional gradient target");
    mass_tolerance();
    int first=decimal_natural(argv[1]),last=decimal_natural(argv[2]),start=decimal_natural(argv[3]),end=decimal_natural(argv[4]),depth=decimal_natural(argv[6]),bits=decimal_natural(argv[7]);
    if(bits<128||bits>4096||depth<0||depth>80)throw std::runtime_error("Invalid arithmetic parameters");
    const mpq_class exact_target=decimal_rational(argv[5]),exact_gradient=argc==9?decimal_rational(argv[8]):mpq_class(1);
    if(first<1||last<first||end<start||last>=Inputs::max_spans||end>=Inputs::max_spans||exact_target<=0||exact_gradient<=0)throw std::runtime_error("Invalid range");
    Box::bits=bits; Box target=Box::rational(exact_target), gradient_target;
    if(argc==9)gradient_target=Box::rational(exact_gradient);
    if(target.lo<=0||(argc==9&&gradient_target.lo<=0)) throw NotEstablished("Target below the working precision");
    Inputs input;
    if(last>=input.nr||end>=input.nc)throw std::runtime_error("Invalid range");
    std::vector<bool> selected(input.nr*input.nc,true);
    if(const char* path=std::getenv("SELECT_SPANS")){
        std::ifstream sites(path);
        if(!sites)throw std::runtime_error("Missing span selection");
        selected.assign(input.nr*input.nc,false);
        std::string left,right;
        while(sites>>left){
            if(!(sites>>right))throw std::runtime_error("Malformed span selection");
            int row=decimal_natural(left),col=decimal_natural(right);
            if(row<first||row>last||col<start||col>end||selected[row*input.nc+col])throw std::runtime_error("Invalid selected span");
            selected[row*input.nc+col]=true;
        }
        if(sites.bad()||!sites.eof())throw std::runtime_error("Malformed span selection");
    }
    int missed=0;
    for(int row=first;row<=last;++row)for(int col=start;col<=end;++col){
        if(!selected[row*input.nc+col])continue;
        disk::Cell cell{input,row,col};
        if(argc==9)cell.gradient_target=gradient_target;
        try{cell.cover(Box::hull(0,1),Box::hull(0,1),target,0,depth);}catch(Unresolved&){std::cerr<<"Unresolved span "<<row<<' '<<col<<'\n';++missed;if(std::getenv("COLLECT_MISSES"))continue;return 2;}
        std::cout<<"DISK "<<std::getenv("SPLINE_PATH")<<' '<<row<<' '<<col<<' '<<cell.leaves<<' '<<bits<<' '<<cell.upper<<' '<<cell.gradient<<' '<<cell.margin<<' '<<cell.stretch<<' '<<cell.radial<<' '<<cell.jacobian<<' '<<cell.metric<<' '<<cell.axial<<' '<<cell.speed_error<<' '<<cell.speed_gradient<<' '<<cell.area.lo<<' '<<cell.area.hi<<' '<<cell.energy.lo<<' '<<cell.energy.hi<<std::endl;
    }
    std::cout.flush();
    if(!std::cout)throw std::runtime_error("Write error on standard output");
    return missed?2:0;
}catch(const Unresolved&){std::cerr<<"Unresolved enclosure\n";return 2;}catch(const NotEstablished& error){std::cerr<<error.what()<<'\n';return 2;}catch(const std::exception& error){std::cerr<<error.what()<<'\n';return 1;}catch(...){std::cerr<<"Unexpected exception\n";return 1;}}
