#include <csignal>
#include "cert_geometry.hpp"
#include "native_mass.hpp"
#include "cert_cartesian.hpp"
#include "residual.hpp"
#include "decimal.hpp"
#include <iostream>

Box unit_box(){return Box::hull(0,1);}
Box midpoint(Box value){mpz_class point=(value.lo+value.hi)/2;return {point,point};}
void demand(bool test){if(!test) throw NotEstablished("Calibration failed");}
void calibrate(){
    Box::bits=384;
    const auto grid=knots(96);
    for(int span:{0,47,95}){
        Box point=(grid[span+tensor_degree]+grid[span+(tensor_degree+1)])/Box(2);
        std::array<Box,(tensor_degree+1)> control;
        for(int slot=0;slot<(tensor_degree+1);++slot){control[slot]=1;for(int index=1;index<=tensor_degree;++index)control[slot]=control[slot]*grid[span+slot+index];}
        for(int deriv=0;deriv<=tensor_degree;++deriv){
            Box expected=1;
            for(int index=0;index<tensor_degree-deriv;++index)expected=expected*point;
            for(int index=0;index<deriv;++index)expected=(tensor_degree-index)*expected;
            auto error=spline_line(grid,span,point,derivative_controls(grid,span,control,deriv),deriv)-expected;
            demand(error.lo<=0 && error.hi>=0 && error.abs_upper()<Box(1).hi/(1L<<30));
        }
    }
    std::cout<<"derivatives 0 to "<<tensor_degree<<" of the clamped basis passed the midpoint consistency test with its degree monomial (error interval containing zero, absolute error below 2^-30) at the midpoints of three spans\n";
    for(int index=0;index<4;++index){
        order=input_order;Series s=Box(index)/Box(3),v=Box(3-index)/Box(3);
        s.term[1][0]=v.term[0][1]=1;
        Series height=2+s,shift=-sq(s)*s*(1+v)/9;
        auto test=curvature(s,v,graph_chart(s,v,height,shift,0));
        Jet h{};AngularJet g{};
        for(int row=0;row<=3;++row){long fact[]={1,1,2,6};h[row]=fact[row]*height.term[row][0];for(int col=0;col<=3-row;++col)g[row][col]=fact[row]*fact[col]*shift.term[row][col];}
        auto ref=derivative(s.val(),v.val(),h,g,1,AXIAL);
        for(auto delta:{test.factor-ref.value,test.ds-ref.ds,test.dv-ref.dv}) demand(delta.lo<=0 && delta.hi>=0 && delta.abs_upper()<Box(1).hi/(1L<<30));
    }
    std::cout<<"base factor and two derivatives passed the consistency test with an independent dyadic formula (difference interval containing zero, absolute error below 2^-30) at four exact sites\n";
    order=input_order;Series s=1,v=1;s.term[1][0]=v.term[0][1]=1;Series correction=Series(1)/8;
    auto warped=curvature(s,v,graph_chart(s,v,0,0,correction));
    Series cosine=trig_even(sq(correction),0),sine=correction*trig_even(sq(correction),1);
    auto error=warped.factor-(((AXIAL+4)*sine-3*(AXIAL+6)*correction/cosine)/cosine).val();
    demand(error.lo<=0 && error.hi>=0 && error.abs_upper()<Box(1).hi/(1L<<30));
    std::cout<<"nonzero cubic normal height passes the axial-focal Hessian test (error interval containing zero, absolute error below 2^-30)\n";
    const Inputs input;
    cartesian_check::check(input,Box(1)/Box(12),Box(1)/Box(6));
    cartesian_check::check(input,Box(1)/Box(3),Box(1)/Box(8));
    std::cout<<"full nested model passed the consistency test with an independent Cartesian trace, both angular derivatives, normal stretch and induced gradient norm (difference intervals containing zero, absolute errors below 2^-26) at two interior sites\n";
}
struct Run {
    const Inputs& input;int row,col,depth; Box target,gradient_target; long leaves=0,attempts=0;
    Box area,energy;
    mpz_class trace=0,gradient=0,physical=0,margin=Box(1).hi,stretch=margin,radial=margin,jac=margin,metric=margin,axial=margin;
    void cell(Box radial_box,Box angular_box,int level){
        ++attempts;
        try{
            Box s,v,sm,vm;
            centered.record();auto center=evaluate(input,row,col,midpoint(radial_box),midpoint(angular_box),sm,vm);
            mpz_class trace_lower=(root(sm*vm)*center.factor).abs_lower();
            if(trace_lower>target.hi || (!zero(gradient_target) && center.induced_gradient.lo>gradient_target.hi)){
                std::cerr<<"Point exceeds target at span ("<<row<<','<<col<<"), local numerators "
                         <<midpoint(radial_box).lo<<' '<<midpoint(angular_box).lo<<", trace and induced gradient lower numerators "
                         <<trace_lower<<' '<<center.induced_gradient.lo<<", denominator "<<Box(1).hi<<'\n';
                throw NotEstablished("Certified point obstruction");
            }
            centered.enclose();auto full=evaluate(input,row,col,radial_box,angular_box,s,v);
            if(full.metric.lo>0 && full.margin.lo>0 && full.stretch.lo>0 && full.radial.lo>0 && full.jacobian.lo>0){
                Box bound=full.factor;
                mpz_class upper=(root(s*v)*bound).abs_upper();
                if(std::getenv("DIAG"))std::cerr<<"depth "<<level<<" upper numerator "<<upper<<'\n';
                mpz_class induced_upper=std::min(full.induced_gradient.hi,(full.gradient/root(full.metric)).hi);
                if(full.measure.lo>0 && full.axial.lo>0 && upper<=target.lo && (zero(gradient_target)||induced_upper<=gradient_target.lo)){
                    trace=std::max(trace,upper);gradient=std::max(gradient,full.gradient.hi);
                    physical=std::max(physical,induced_upper);
                    margin=std::min(margin,full.margin.lo);stretch=std::min(stretch,full.stretch.lo);
                    radial=std::min(radial,full.radial.lo);jac=std::min(jac,full.jacobian.lo);metric=std::min(metric,full.metric.lo);
                    axial=std::min(axial,full.axial.lo);
                    auto endpoint=[&](bool radial,const mpz_class& spot){
                        const auto& knots=radial?input.rows:input.cols;
                        int span=(radial?row:col)+tensor_degree;
                        Box coordinate=Box::intersect(knots[span]+(knots[span+1]-knots[span])*Box(spot,spot),Box::hull(knots[span],knots[span+1]));
                        return radial?Profiles::map_range(coordinate,Box(1)/input.tau):coordinate;
                    };
                    const Box sl=endpoint(true,radial_box.lo),sr=endpoint(true,radial_box.hi),vl=endpoint(false,angular_box.lo),vr=endpoint(false,angular_box.hi);
                    Box mass=native_mass(sl,sr,vl,vr,true)*full.measure*square(full.factor);
                    if(!mass_resolved(mass,sl,sr,vl,vr))throw Unresolved{};
                    area=area+native_mass(sl,sr,vl,vr,false)*full.measure;
                    energy=energy+mass;
                    ++leaves;return;
                }
            }
        }catch(Unresolved&){}
        if(level>=depth){std::cerr<<"unresolved row "<<row<<" col "<<col<<" local (dyadic numerators) "<<radial_box.lo<<' '<<angular_box.lo<<" depth "<<level<<'\n';throw Unresolved{};}
        const bool split_angle=radial_box.lo==radial_box.hi || (angular_box.lo!=angular_box.hi && level%2);
        auto box=split_angle?angular_box:radial_box;auto mid=midpoint(box);
        for(Box half:{Box(box.lo,mid.lo),Box(mid.hi,box.hi)}) cell(split_angle?radial_box:half,split_angle?half:angular_box,level+1);
    }
    void print(std::string_view label) const {
        std::cout<<label<<' '<<row<<' '<<col<<' '<<leaves<<' '<<attempts<<' '<<Box::bits<<' '<<trace<<' '<<gradient<<' '<<physical<<' '<<margin<<' '<<stretch<<' '<<radial<<' '<<jac<<' '<<metric<<' '<<axial<<' '<<area.lo<<' '<<area.hi<<' '<<energy.lo<<' '<<energy.hi<<std::endl;
    }
};
static int finished(){std::cout.flush();if(!std::cout){std::cerr<<"Write error on standard output\n";return 1;}return 0;}
int main(int argc,char** argv){std::signal(SIGPIPE,SIG_IGN);try{
    mass_tolerance();
    if(argc==2 && std::string(argv[1])=="calibrate"){calibrate();return finished();}
    if(argc==7 && std::string(argv[1])=="face"){
        std::string face=argv[2];
        if(face!="seam" && face!="focal" && face!="axial")throw std::runtime_error("Unknown face");
        int first=decimal_natural(argv[3]),last=decimal_natural(argv[4]),depth=decimal_natural(argv[6]);
        const mpq_class exact_target=decimal_rational(argv[5]);
        if(first>last || last>=(face=="axial"?Inputs::angular_spans:Inputs::radial_spans) || depth>40 || exact_target<=0)throw std::runtime_error("Invalid face range");
        Box target=Box::rational(exact_target);
        if(target.lo<=0)throw NotEstablished("Target below the working precision");
        Inputs input;
        if(first<0 || first>last || last>=(face=="axial"?input.nc:input.nr) || depth<0 || depth>40 || target.lo<=0)throw std::runtime_error("Invalid face range");
        for(int index=first;index<=last;++index){
            int row=face=="axial"?input.nr-1:index;
            int col=face=="axial"?index:(face=="seam"?0:input.nc-1);
            Run run{input,row,col,depth,target,0};
            run.cell(face=="axial"?Box(1):unit_box(),face=="axial"?unit_box():Box(face=="seam"?0:1),0);
            run.print(face);
        }
        return finished();
    }
    if(argc==6 && std::string(argv[1])=="point"){Box::bits=384;
        int row=decimal_natural(argv[2]),col=decimal_natural(argv[3]);
        Box rr=Box::rational(decimal_rational(argv[4])),cc=Box::rational(decimal_rational(argv[5])),s,v;
        if(rr.lo<0||rr.hi>Box(1).hi||cc.lo<0||cc.hi>Box(1).hi||row>=Inputs::radial_spans||col>=Inputs::angular_spans)throw std::runtime_error("Invalid point");
        Inputs input;
        if(row>=input.nr||col>=input.nc)throw std::runtime_error("Invalid span");
        auto result=evaluate(input,row,col,rr,cc,s,v);
        for(auto value:{s,v,root(s*v)*result.factor,result.gradient,result.margin,result.stretch,result.radial,result.jacobian,result.metric,result.axial,result.induced_gradient})std::cout<<value.lo<<' '<<value.hi<<'\n';
        return finished();
    }
    if(argc!=8 && argc!=9)throw std::runtime_error("usage: verify first-row last-row first-col last-col target max-depth bits [induced-gradient-target]");
    int first=decimal_natural(argv[1]),last=decimal_natural(argv[2]),start=decimal_natural(argv[3]),end=decimal_natural(argv[4]),depth=decimal_natural(argv[6]),bits=decimal_natural(argv[7]);
    if(bits<128||bits>1024)throw std::runtime_error("Invalid precision");
    if(first>last||start>end||last>=Inputs::radial_spans||end>=Inputs::angular_spans||depth>80)throw std::runtime_error("Invalid box range");
    Box::bits=bits;
    const mpq_class exact_target=decimal_rational(argv[5]),exact_gradient=argc==9?decimal_rational(argv[8]):mpq_class(1);
    if(exact_target<=0||exact_gradient<=0) throw std::runtime_error("Targets must be positive");
    Box target=Box::rational(exact_target);
    Box gradient_target;
    if(argc==9)gradient_target=Box::rational(exact_gradient);
    if(target.lo<=0||(argc==9&&gradient_target.lo<=0)) throw NotEstablished("Target below the working precision");
    Inputs input;
    if(last>=input.nr||end>=input.nc)throw std::runtime_error("Invalid box range");
    for(int row=first;row<=last;++row)for(int col=start;col<=end;++col){
        Run run{input,row,col,depth,target,gradient_target};run.cell(unit_box(),unit_box(),0);
        run.print("PASS");
    }
    return finished();
}catch(const Unresolved&){std::cerr<<"Unresolved enclosure\n";return 2;}catch(const NotEstablished& err){std::cerr<<err.what()<<'\n';return 2;}catch(const std::exception& err){std::cerr<<err.what()<<'\n';return 1;}catch(...){std::cerr<<"Unexpected exception\n";return 1;}}
