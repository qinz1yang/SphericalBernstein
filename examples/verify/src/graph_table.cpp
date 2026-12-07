#include <csignal>
#include "correction.hpp"
#include "decimal.hpp"
#include <iostream>
#include "graph_table.hpp"
#include "graph_quadratic.hpp"

Changes entries(GraphDelta value) {return {value.mass_ratio,value.potential,value.bb,value.bd,value.dd,value.cov_bb,value.cov_bd,value.cov_dd};}
struct Generator {
    Correction graph;
    std::map<std::pair<int,int>,ExtendedAngular> ranges;
    const ExtendedAngular& range(int depth,int index) {
        auto key=std::pair(depth,index);
        auto it=ranges.find(key);
        if(it==ranges.end()) it=ranges.emplace(key,graph.angle(Cell(depth,index))).first;
        return it->second;
    }
    static bool contained(const Changes& values,const Changes& target) {
        for(size_t index=0;index<values.size();++index)
            if(!(values[index].lo>=target[index].lo && values[index].hi<=target[index].hi)) return false;
        return true;
    }
    bool leaf(int rd,int ri,int ad,int ai,const Changes& target) {
        try {
            const auto& angular=range(ad,ai);
            Correction::Thirds high{},high_point{};
            auto data=graph.inputs(radial(rd,ri),angular,&high,&angular.fourth_value);
            try {
                auto plain=std::apply([](auto... fields){return graph_delta(fields...);},data);
                auto values=entries(plain);
                if(contained(values,target)) return true;
            } catch(const Unresolved&) {}
            const auto& midpoint=range_point(ad,ai);
            auto point=graph.inputs(radial(rd,ri,true),midpoint,&high_point,&midpoint.fourth_value);
            const auto values=entries(quadratic_delta(data,point,high,high_point));
            return contained(values,target);
        } catch(const Unresolved&) {return false;}
    }
    const ExtendedAngular& range_point(int depth,int index) {
        auto key=std::pair(-depth,index);
        auto it=ranges.find(key);
        if(it==ranges.end()) it=ranges.emplace(key,graph.angle(Cell(Cell(depth,index).middle))).first;
        return it->second;
    }
    std::map<std::pair<int,int>,GraphRadial> cached_rows;
    const GraphRadial& radial(int depth,int index,bool center=false) {
        auto key=std::pair(center ? -depth : depth,index);
        auto it=cached_rows.find(key);
        if(it==cached_rows.end()) {
            Cell cell(depth,index);
            it=cached_rows.emplace(key,graph.radial(center ? Cell(cell.middle) : cell)).first;
        }
        return it->second;
    }
    long certify(int rd,int ri,int ad,int ai,const Changes& target,int bias) {
        if(leaf(rd,ri,ad,ai,target)) return 1;
        if(rd>=24 || ad>=22) {std::cerr<<"Cover depth exhausted at "<<rd<<' '<<ri<<' '<<ad<<' '<<ai<<'\n';throw Unresolved{};}
        if(rd-8-bias<=ad-6) {
            auto left=certify(rd+1,2*ri,ad,ai,target,bias);
            return left+certify(rd+1,2*ri+1,ad,ai,target,bias);
        }
        auto left=certify(rd,ri,ad+1,2*ai,target,bias);
        return left+certify(rd,ri,ad+1,2*ai+1,target,bias);
    }
};
static int checked_main(int argc,char** argv) {
    if(argc!=6) throw std::runtime_error("Invalid arguments");
    const int first=decimal_natural(argv[2]),last=decimal_natural(argv[3]),start=decimal_natural(argv[4]),end=decimal_natural(argv[5]);
    if(first>=last || last>Table::radial || start>=end || end>Table::angular) throw std::runtime_error("Invalid arguments");
    rounding();
    Table table(argv[1]);
    Generator program;
    for(int row=first;row<last;++row) {
        program.cached_rows.clear();
        for(int col=start;col<end;++col) {
#if AXIAL == 4
            int bias=row>248 ? 2 : (row>220 || (row>=128 && row<192 && col>=12 && col<46) ? 1 : 0);
            if(row<244 && col>56) bias=-1;
#else
            int bias=0;
#endif
            auto leaves=program.certify(8,row,6,col,table.data[row*Table::angular+col],bias);
            std::cout<<row<<' '<<col<<' '<<leaves<<std::endl;
        }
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
