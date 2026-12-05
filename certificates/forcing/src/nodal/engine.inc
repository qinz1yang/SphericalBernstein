#include "cert_disk.hpp"
#include <iostream>

namespace disk {
using Series = Poly;
int order;
Box measure_factor;
struct Source {
    Model base{"inputs/folded-base.model"};
    std::vector<std::vector<Box>> radial = base.harmonic;
    Box tau;
    int restricted_span=-1;
    Box parameter_box;
    std::vector<Box> mesh = knots(512);
    std::array<std::array<Box,525>,96> bands;
    explicit Source(const char* file) {
        std::string tag;
        int degree, count, spans;
        std::ifstream seed("inputs/seed.model"), fit(file);
        if (!(seed >> tag >> degree >> count) || tag!="NORMAL1" || degree!=34 || count!=12) throw std::runtime_error("Seed header");
        radial.push_back(base.height);
        for(int band=0;band<count;++band){
            std::vector<Box> row;
            for(int col=0;col<=degree;++col) row.push_back(read_dyadic(seed));
            radial.push_back(row);
        }
        if (!(fit >> tag >> spans >> degree >> count) || (tag!="CARTAN_BAND_FULL_Q1" && tag!="CARTAN_FULL_RATIONAL" && tag!="CARTAN_FULL_SPAN_BOX") || degree!=13 || count!=96 || spans!=512) throw std::runtime_error("Profile header");
        tau=read_wide(fit);
        if(tag=="CARTAN_FULL_SPAN_BOX"){
            mpq_class radius;
            if(!(fit>>restricted_span>>radius) || restricted_span<0 || restricted_span>=512 || radius<=0 || radius>1) throw std::runtime_error("Parameter domain");
            auto bound=Box::rational(radius);
            parameter_box=Box(-bound.hi,bound.hi);
        }
        for(int band=0;band<count;++band) for(int row=std::min(3*band,14);row<525;++row) {
            if(restricted_span>=0){
                if(row<restricted_span || row>restricted_span+13) continue;
                mpq_class lower,upper;
                if(!(fit>>lower>>upper) || upper<lower) throw std::runtime_error("Invalid coefficient range");
                bands[band][row]=Box::hull(Box::rational(lower),Box::rational(upper));
            } else if(tag=="CARTAN_FULL_RATIONAL"){
                mpq_class value;
                if(!(fit>>value) || value.get_den()<=0) throw std::runtime_error("Bad rational coefficient");
                bands[band][row]=Box::rational(value);
            } else bands[band][row]=read_wide(fit);
        }
        if(fit>>tag || seed>>tag) throw std::runtime_error("Extra data");
    }
};
#include "helpers.inc"
#include "chart.inc"
#include "geometry.inc"

struct Span {
    Source& source;
    int span;
    Box origin;
    std::vector<std::vector<Box>> radial;
    Span(Source& source,int span):source(source),span(span),origin(middle(Box::hull(source.mesh[span+13],source.mesh[span+14]))) {
        for(int band=0;band<(span==0?5:96);++band){
            std::array<Box,14> controls;
            std::copy_n(source.bands[band].begin()+span,14,controls.begin());
            std::vector<Box> row;
            long factorial=1;
            for(int deriv=0;deriv<14;++deriv){
                if(deriv) factorial*=deriv;
                row.push_back(spline_line(source.mesh,span,origin,derivative_controls(source.mesh,span,controls,deriv),deriv)/Box(factorial));
            }
            radial.push_back(row);
        }
    }
    Box physical(Box coordinate) const {return source.tau*coordinate/(1-(1-source.tau)*coordinate);}
    Poly evaluate(Box sb,Box vb,Box parameter) const {
        Poly s=variable(sb,0),v=variable(vb,1);
        auto denom=[&](Box scale){return Poly(scale)+Poly(1-scale)*s;};
        auto rows=profiles(source,s/denom(source.base.tau));
        Poly gate=s/denom(source.base.gate),cube=gate*sq(gate),gpow=cube;
        Poly odd=1,inverse=power(denom(source.base.gate),-1),spow=inverse*sq(inverse),shift,seed;
        Poly last=1,angle=1,angular=2*v-1;
        for(int mode=0;mode<=source.base.angular_degree;++mode){
            shift=shift+gpow*angle*rows[mode];gpow=gpow*cube;
            if(mode<12){if(mode) odd=2*angle-odd;seed=seed+spow*odd*rows[source.base.angular_degree+2+mode];spow=spow*cube;}
            Poly next=mode?2*angular*angle-last:angular;last=angle;angle=next;
        }
        Poly offset=s/denom(source.tau)-Poly(origin),amplitude;
        Box center=middle(vb);
        std::vector<Box> even{1},legendre{1};
        for(int band=0;band<int(radial.size());++band){
            amplitude=amplitude+horner(radial[band],offset)*horner(legendre,v-Poly(center));
            int ell=2*band+1;
            even.emplace_back();legendre.emplace_back();
            for(int index=band+1;index>=0;--index){
                even[index]=((2*ell+1)*(center*legendre[index]+(index?legendre[index-1]:Box(0)))-ell*even[index])/Box(ell+1);
                legendre[index]=((2*ell+3)*even[index]-(ell+1)*legendre[index])/Box(ell+2);
            }
        }
        Poly scale=power(denom(source.tau),-1);
        order=7;
        return compact(s,v,graph_chart(s,v,rows[source.base.angular_degree+1],shift,seed+scale*sq(scale)*amplitude),parameter);
    }
};
}

#include "point.hpp"
#include "fast.hpp"

Box part(Box left, Box right,int depth,long index){
    if(depth<0 || depth>40 || index<0 || index>=(1L<<depth)) throw std::runtime_error("Bad subdivision");
    Box width=(right-left)/Box(1L<<depth);
    return Box::hull(left+index*width,left+(index+1)*width);
}
Box positive(Box value){return Box(std::max(mpz_class(0),value.lo),std::max(mpz_class(0),value.hi));}
Box magnitude(Box value){auto upper=value.abs_upper();return Box(upper,upper);}
void output(const std::array<Box,3>& bounds, Box sb, Box vb){
    for(auto bound:bounds) std::cout<<bound.abs_upper()<<' ';
    if(std::getenv("FORCING_ENERGY")){
        Box radial=positive(sb),angular=positive(vb);
        Box weight=4*radial*root(radial)*positive(1-sb)*disk::measure_factor;
        Box width(sb.hi-sb.lo,sb.hi-sb.lo);
        Box increment=root(Box(angular.hi,angular.hi))-root(Box(angular.lo,angular.lo));
        std::cout<<(weight*width*increment*square(bounds[0])).hi<<' ';
    }
    std::cout<<"/ 2^"<<Box::bits<<'\n';
}
std::array<Box,3> interpolate(const disk::Span& patch,Box sb,Box vb,Box parameter,int degree,int dilation){
    if(degree<0 || degree==1 || degree>128 || dilation<1 || dilation>64) throw std::runtime_error("Bad interpolation dimensions");
    auto extended=[&](Box domain){
        auto center=disk::middle(domain);
        mpz_class radius=dilation*(domain-center).abs_upper();
        return Box(center.lo-radius,center.hi+radius);
    };
    Box wide_s=extended(sb),wide_v=extended(vb);
    auto factor=patch.evaluate(wide_s,wide_v,parameter);
    disk::Poly rad=disk::variable(wide_s,0),angle=disk::variable(wide_v,1);
    std::array<disk::Poly,3> fields{factor,factor+2*rad*disk::ds(factor),3*(factor+2*angle*disk::dv(factor))};
    Box rho=Box(7*dilation)/Box(4),axis=(rho+Box(1)/rho)/Box(2);
    for(int axis_index=0;axis_index<2;++axis_index){
        Box domain=axis_index?vb:sb;
        Box half=magnitude(domain-disk::middle(domain));
        if((half*axis).hi>disk::radii[4][axis_index].lo) throw std::runtime_error("Ellipse containment failed");
    }
    std::array<Box,3> weights{root(positive(sb*vb)),root(positive((1-sb)*vb)),root(positive(sb*(1-vb)))};
    Box divisor=1,tail;
    for(int trial=1;trial<=128;++trial){
        divisor=divisor*rho;
        if(degree && trial!=degree) continue;
        if(!degree && (trial<4 || (trial&(trial-1)) && (trial%3 || ((trial/3)&(trial/3-1))))) continue;
        tail=Box(16)/(divisor*(rho-1)*(1-Box(1)/rho));
        bool sufficient=true;
        for(int field=0;field<3;++field){
            auto bounded=disk::shrink(fields[field],4);
            mpz_class major=trial>=disk::degree?bounded.error:bounded.norm();
            sufficient &= (2*(field?10000:10000000)*weights[field]*tail*Box(major,major)).hi<Box(1).lo;
        }
        if(degree || sufficient){degree=trial;break;}
    }
    if(!degree) throw Unresolved{};
    std::vector<point::Radial> rows;
    std::vector<point::Angular> cols;
    std::vector<Box> radial,angular;
    for(int index=0;index<=degree;++index){
        Box node=(1+cosine_knot(index,degree))/Box(2);
        auto map=[&](Box domain){return Box(domain.lo,domain.lo)+node*Box(domain.hi-domain.lo,domain.hi-domain.lo);};
        radial.push_back(map(sb));angular.push_back(map(vb));
        rows.emplace_back(patch,radial.back());cols.emplace_back(patch,angular.back());
    }
    std::array<Box,3> peaks{};
    if(std::getenv("FAST_NODES")){
        fast::rounding();
        std::feclearexcept(FE_ALL_EXCEPT);
        std::vector<fast::Data> fast_rows,fast_cols;
        for(const auto& row:rows) fast_rows.emplace_back(row);
        for(const auto& col:cols) fast_cols.emplace_back(col);
        std::array<double,3> maxima{};
        for(int row=0;row<=degree;++row) for(int col=0;col<=degree;++col){
            auto values=fast::values(fast_rows[row],fast_cols[col],fast::Binary(radial[row]),fast::Binary(angular[col]),fast::Binary(parameter));
            for(int field=0;field<3;++field){
                if(!std::isfinite(values[field].lo) || !std::isfinite(values[field].hi) || values[field].lo>values[field].hi) throw Unresolved{};
                maxima[field]=std::max({maxima[field],-values[field].lo,values[field].hi});
            }
        }
        if(std::fetestexcept(FE_OVERFLOW|FE_INVALID|FE_DIVBYZERO)) throw Unresolved{};
        for(int field=0;field<3;++field) peaks[field]=Box::rational(mpq_class(maxima[field]));
    } else for(int row=0;row<=degree;++row) for(int col=0;col<=degree;++col){
        auto values=point::values(rows[row],cols[col],radial[row],angular[col],parameter);
        for(int field=0;field<3;++field){auto value=magnitude(values[field]);if(value.hi>peaks[field].hi) peaks[field]=value;}
    }
    for(int field=0;field<3;++field){
        auto bounded=disk::shrink(fields[field],4);
        mpz_class major=degree>=disk::degree?bounded.error:bounded.norm();
        Box norm=2;
        for(int index=1;index<=degree;++index) norm=norm+Box(1)/Box(index);
        peaks[field]=weights[field]*(square(norm)*peaks[field]+tail*Box(major,major));
    }
    return peaks;
}
