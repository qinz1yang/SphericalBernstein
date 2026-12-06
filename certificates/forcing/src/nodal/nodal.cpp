#include "engine.inc"
#include "fixed-interval.hpp"
#include <algorithm>
#include <cstdio>
#include <map>
#include <sstream>
#include <string>
#include <tuple>
#include <vector>

using Data = fixed_interval::Data;
using Fixed = fixed_interval::Fixed;
using Cache = std::map<std::tuple<int,long,int>,std::vector<Data>>;

Box mapped(Box domain,int index,int degree){
    Box unit=(1+cosine_knot(index,degree))/Box(2);
    return Box(domain.lo,domain.lo)+unit*Box(domain.hi-domain.lo,domain.hi-domain.lo);
}

void cell(const disk::Span& patch,Box parameter,int rd,long ri,int ad,long ai,int exponent,
          Cache& angular,Cache& radial,int extra=0){
    Box sb=part(patch.physical(patch.source.mesh[patch.span+13]),patch.physical(patch.source.mesh[patch.span+14]),rd,ri);
    Box vb=part(0,1,ad,ai);
    try {
        auto field=patch.evaluate(sb,vb,parameter);
        auto model=disk::shrink(field,4);
        Box beta=root(positive((1-sb)*vb))*(field.val()+2*sb*disk::ds(field).val());
        Box delta=3*root(positive(1-vb))*(field.val()+2*vb*disk::dv(field).val());
        Box grad=square(beta)+square(delta);
        Box width(sb.hi-sb.lo,sb.hi-sb.lo),height(vb.hi-vb.lo,vb.hi-vb.lo);
        Box spatial=8*width*height*square(positive(sb))*root(positive(sb))*positive(1-sb)*root(positive(vb));
        Box geometry=disk::measure_factor, weight=spatial*geometry, clear=disk::clear_squared;
        Box rho=Box(7)/Box(4),axis=(rho+Box(1)/rho)/Box(2);
        if((magnitude(sb-disk::middle(sb))*axis).hi>disk::radii[4][0].lo ||
           (magnitude(vb-disk::middle(vb))*axis).hi>disk::radii[4][1].lo) throw Unresolved{};
        Box tail=8*Box(model.error,model.error)/((rho-1)*(1-Box(1)/rho));
        Box norm=magnitude(field.val()), sample=norm;
        int degree=0;
        if(((weight*square(norm)).hi<<(exponent+9+rd+ad))>=Box(1).lo){
            for(degree=1;degree<=192;++degree){
                bool supported=!(degree&(degree-1)) || (degree%3==0 && !((degree/3)&(degree/3-1)));
                if(degree>disk::degree && supported && ((4*weight*square(tail)).hi<<(exponent+9+rd+ad))<Box(1).lo) break;
                tail=tail/rho;
            }
            if(degree>192) throw Unresolved{};
            auto& rows=radial[{rd,ri,degree}];
            auto& cols=angular[{ad,ai,degree}];
            if(rows.empty()) for(int index=0;index<=degree;++index) rows.emplace_back(point::Radial(patch,mapped(sb,index,degree)));
            if(cols.empty()) for(int index=0;index<=degree;++index) cols.emplace_back(point::Angular(patch,mapped(vb,index,degree)));
            Box sum;
            std::vector<Fixed> angles;
            for(int col=0;col<=degree;++col) angles.emplace_back(mapped(vb,col,degree));
            for(int row=0;row<=degree;++row){
                Fixed radius(mapped(sb,row,degree));
                for(int col=0;col<=degree;++col){
                    Box value=fixed_interval::scalar(rows[row],cols[col],radius,angles[col],Fixed(parameter));
                    sum=sum+((row==0 || row==degree)?1:2)*((col==0 || col==degree)?1:2)*square(value);
                }
            }
            sample=root(sum/Box(4*degree*degree));
            norm.hi=std::min(norm.hi,(sample+2*tail).hi);
            norm.lo=0;
        } else tail=0;
        if((grad.hi<<27)>=Box(1).lo){
            auto tight=interpolate(patch,sb,vb,parameter,0,1);
            grad.hi=std::min(grad.hi,(square(tight[1])+square(tight[2])/Box(sb.hi,sb.hi)).hi);
        }
        std::cout<<rd<<' '<<ri<<' '<<ad<<' '<<ai<<' '<<degree<<' '<<(weight*square(norm)).hi<<' '
                 <<grad.hi<<' '<<square(norm).hi<<' '<<spatial.hi<<' '<<geometry.hi<<' '<<clear.hi<<' '
                 <<sample.hi<<' '<<tail.hi<<'\n';
    } catch(const Unresolved&){
        if(extra>=24) throw;
        bool split_radial=extra%4==3;
        for(int side=0;side<2;++side)
            cell(patch,parameter,rd+split_radial,split_radial?2*ri+side:ri,ad+!split_radial,split_radial?ai:2*ai+side,exponent,angular,radial,extra+1);
    }
}

int main(int argc,char** argv) try {
    if(argc!=4) throw std::runtime_error("nodal SPAN EXPONENT PARTITION");
    Box::bits=512;
    setenv("FORCING_ENERGY","1",1);
    setenv("FAST_NODES","1",1);
    int span=whole(argv[1],0,511),exponent=whole(argv[2],1,350);
    Cache angular;
    std::string input;
    while(std::getline(std::cin,input)){
        if(input.find('\0')!=std::string::npos) throw std::runtime_error("NUL byte in node input");
        auto fields=words(input);
        if(fields.size()!=4) throw std::runtime_error("Malformed node input");
        long node=whole(fields[0],0,1L<<30);
        mpq_class low=fraction(fields[1]),high=fraction(fields[2]);
        const std::string& profile=fields[3];
        disk::Source source(profile.c_str());
        if(source.restricted_span!=span || low<0 || high>1 || high<low) throw std::runtime_error("Invalid input domain");
        disk::Span patch(source,span);
        Box parameter=Box::hull(Box::rational(low),Box::rational(high));
        Cache radial;
        std::ifstream partition(argv[3]);
        std::string line;
        if(!std::getline(partition,line) || line!="dyadic start cells") throw std::runtime_error("Missing partition");
        std::cout<<"node "<<node<<'\n';
        long cells=0;
        while(std::getline(partition,line)){
            auto box=words(line);
            if(box.size()!=4) throw std::runtime_error("Invalid cell");
            int rd=whole(box[0],0,40),ad=whole(box[2],0,40);
            long ri=whole(box[1],0,(1L<<rd)-1),ai=whole(box[3],0,(1L<<ad)-1);
            cell(patch,parameter,rd,ri,ad,ai,exponent,angular,radial);
            ++cells;
        }
        if(partition.bad()) throw std::runtime_error("Read error in partition");
        if(cells==0) throw std::runtime_error("Empty partition");
        if(!(std::cout<<std::flush)) throw std::runtime_error("Write error on standard output");
    }
    if(std::cin.bad() || std::ferror(stdin)) throw std::runtime_error("Read error in node input");
} catch(const Unresolved&){std::cerr<<"Spatial refinement exhausted\n";return 2;}
catch(const std::exception& error){std::cerr<<error.what()<<'\n';return 1;}
