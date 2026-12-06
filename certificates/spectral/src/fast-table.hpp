#pragma once
#include "atlas.hpp"
#include <cstring>
#define main streamed_checker_main
#include "verify.cpp"
#undef main

namespace fast_table {
using fast_geometry::Atlas;
using fast_geometry::Values;
using namespace energy_interval;

struct Axial { Binary target,weight,gamma_sq,transport; };
struct Angular { Binary wall,sine,sinc_ratio; };
class Grid {
    const int rows,columns;
    Box start=logarithm(fast_geometry::left_q), dx=(logarithm(Box(16))-start)/Box(rows), dz=pi_bound()/Box(6*columns);
    Axial axial(Box coordinate) const {
        const auto log_q=start+dx*coordinate, q=exponential(log_q);
        const auto value=[](const mpz_class& endpoint) {
            const Box point(endpoint,endpoint);
            const auto radius=exponential(point);
            return weight(fast_geometry::reference_d,radius,point)/root(1+fast_geometry::reference_d/square(radius));
        };
        auto density=hull(value(log_q.lo),value(log_q.hi));
        const auto center=fast_geometry::reference_d, param=fast_geometry::slab, radius_sq=square(q);
        const Box peak=logarithm((3+center)/Box(5))/Box(2);
        if(log_q.lo<=peak.hi && peak.lo<=log_q.hi) density=hull(density,weight(center,exponential(peak),peak)/root(1+center/square(exponential(peak))));
        return {Binary(1-Box(1)/(1+radius_sq)),Binary(density),Binary(1+param/radius_sq), Binary((param-center)*(6*radius_sq-3)/(2*(radius_sq+param)*(radius_sq+center)))};
    }
    Angular angular(Box coordinate) const {
        const auto gap=(columns-coordinate)*dz, phase=3*gap;
        auto sine=sine_range(phase);
        if(phase.hi>=(pi_bound()/Box(2)).lo) sine.hi=Box(1).hi;
        return {Binary(square(sine_range(gap))),Binary(sine),Binary(3*dz*sinc(phase))};
    }
    std::vector<Axial> axial_boxes, axial_edges, axial_centers;
    std::vector<Angular> angular_boxes, angular_edges, angular_centers;
    const Atlas& atlas;
    const int steps;
    static double middle(Binary value) { return value.lo+(value.hi-value.lo)/2; }

    static void line(std::ofstream& file,const Values& values) {
        static constexpr char hex[]="0123456789abcdef";
        char record[204];
        int cursor=0;
        for(auto value:values) {
            if(!std::isfinite(value.lo) || !std::isfinite(value.hi) || value.lo>value.hi) throw std::runtime_error("Invalid table enclosure");
            for(auto endpoint:{value.lo,value.hi}) {
                std::uint64_t bits;
                std::memcpy(&bits,&endpoint,sizeof bits);
                for(int pos=60;pos>=0;pos-=4) record[cursor++]=hex[(bits>>pos)&15];
                record[cursor++]=' ';
            }
        }
        record[cursor-1]='\n';
        file.write(record,cursor);
    }
public:
    Grid(const Atlas& charts,int subdivisions,int row_count,int column_count):rows(row_count),columns(column_count),atlas(charts),steps(subdivisions) {
        for(int index=0;index<rows*steps;++index) axial_boxes.push_back(axial(hull(ratio(index,steps),ratio(index+1,steps))));
        for(int index=0;index<columns*steps;++index) angular_boxes.push_back(angular(hull(ratio(index,steps),ratio(index+1,steps))));
        for(int index=0;index<=rows;++index) {
            axial_edges.push_back(axial(index));
            if(index<rows) axial_centers.push_back(axial(ratio(2*index+1,2)));
        }
        for(int index=0;index<=columns;++index) {
            angular_edges.push_back(angular(index));
            if(index<columns) angular_centers.push_back(angular(ratio(2*index+1,2)));
        }
    }

    void tables(const std::string& prefix,bool direct) const {

        const char* shift = std::getenv("INDUCED_SHIFT");
        if (!shift || (std::string(shift) != "minus" && std::string(shift) != "plus")) throw std::runtime_error("Expected INDUCED_SHIFT minus or plus");
        const bool faces = std::string(shift) == "minus";
        if (!direct) throw std::runtime_error("Expected direct matrix mode");
        if (!case_record::output()) throw std::runtime_error("Expected RECORD_PATH for the matrix record");
        const auto& ref = fast_geometry::reference_d;
        if (ref.lo != ref.hi || ref.lo < 0) throw std::runtime_error("Invalid reference");
        std::cout << "reference " << ref.lo << "/2^" << ::Box::bits << '\n';
        std::ofstream lower,trial;
        if(!direct) {
            lower.exceptions(std::ios::failbit|std::ios::badbit);
            trial.exceptions(std::ios::failbit|std::ios::badbit);
            lower.open(prefix+"-lower.tbl"); trial.open(prefix+"-trial.tbl");
            lower<<"lower "<<rows<<' '<<columns<<' '<<steps<<'\n';
            trial<<"trial "<<rows<<' '<<columns<<' '<<steps<<'\n';
        }
        const int stride=2*columns-1, lower_size=rows*stride+columns, trial_size=(rows-1)*columns;
        Band lower_band(direct?lower_size:1,direct?stride:0),trial_band(direct?trial_size:1,direct?columns+1:0);
        std::vector<Values> lower_boxes(steps*steps),trial_boxes(steps*steps);
        std::vector<Binary> x_flux((rows+1)*columns), z_flux(rows*(columns+1));
        const Binary delta_x(dx), delta_z(dz);
        for(int row=0;row<=rows;++row) for(int col=0;col<columns;++col) {
            const auto& edge=axial_edges[row];
            auto& flux=x_flux[row*columns+col];
            if(row==rows) continue;
            if(!row) { flux=-edge.weight*delta_z*root(edge.gamma_sq)*Binary(fast_geometry::robin_exponent)/4; continue; }
            const auto cut=row*3<rows?1-Binary(ratio(3*row,rows)):Binary(0);
            const auto blend=square(cut)*(3-2*cut);
            const auto fields=atlas.evaluate(edge.target,angular_centers[col].wall);
            flux=edge.weight*delta_z*((1-blend)*middle(fields[3])-blend);
        }
        for(int row=0;row<rows;++row) for(int col=1;col<columns;++col) {
            const auto& edge=angular_edges[col];
            z_flux[row*(columns+1)+col]=edge.sine*middle(atlas.evaluate(axial_centers[row].target,edge.wall)[4]);
        }

        if (faces) {
            for (const auto& flux : x_flux) case_record::box(flux);
            for (const auto& flux : z_flux) case_record::box(flux);
        }
        for(int row=0;row<rows;++row) for(int col=0;col<columns;++col) {
            const bool focal=col+1==columns;
            for(int first=0;first<steps;++first) for(int second=0;second<steps;++second) {
                const auto& axial=axial_boxes[row*steps+first];
                const auto& angular=angular_boxes[col*steps+second];
                const auto form=atlas.evaluate(axial.target,angular.wall);
                const auto angular_weight=focal?angular.sinc_ratio:angular.sine;
                const auto bare=axial.weight*delta_x,scale=bare*angular_weight*delta_z;
                const auto physical=[&](double shift) -> Values {
                    const auto axial_k=axial.gamma_sq*(form[0]+shift), transport=axial.transport;
                    return {scale*axial_k/square(delta_x),scale*(form[1]+shift)/square(delta_z),
                        scale*form[2]/(delta_x*delta_z),scale*(form[3]-transport*axial_k)/delta_x,scale*(form[4]-transport*form[2])/delta_z,scale*(form[5]-shift+2*transport*form[3]-square(transport)*axial_k)};
                };
                const auto trial_box=physical(0);
                if(direct) trial_boxes[first*steps+second]=trial_box;
                else line(trial,trial_box);
                auto adjusted=trial_box;
                const Binary time(double(first)/steps,double(first+1)/steps),angle(double(second)/steps,double(second+1)/steps);
                const auto left=x_flux[row*columns+col],right=x_flux[(row+1)*columns+col];
                const auto bottom=z_flux[row*(columns+1)+col],top=z_flux[row*(columns+1)+col+1];
                adjusted[3]=adjusted[3]-angular_weight*(left+time*(right-left));
                adjusted[4]=adjusted[4]-bare*(focal?(1-angle)*bottom:bottom+angle*(top-bottom));
                adjusted[5]=adjusted[5]+angular_weight*(right-left)+bare*(focal?-2*bottom:top-bottom);
                if(direct) lower_boxes[first*steps+second]=adjusted;
                else line(lower,adjusted);
            }
            if(direct) {
                const auto lower_block=!faces ? energy_verify::Block{} : energy_verify::lower_with([&](int first,int second){ return lower_boxes[first*steps+second]; },steps,focal);
                const auto trial_block=faces ? energy_verify::Block{} : energy_verify::negative_trial_with([&](int first,int second){ return trial_boxes[first*steps+second]; },steps,focal);
                case_record::block(faces ? lower_block : trial_block);
                const int base=row*stride;
                const std::array<int,4> lower_ids{base+col,base+stride+col,col?base+columns+col-1:-1,focal?-1:base+columns+col};
                const auto node=[&](int axial,int angular) { return axial==0||axial==rows||angular==0?-1:(axial-1)*columns+angular-1; };
                const std::array<int,4> trial_ids{node(row,col),node(row+1,col),node(row,col+1),node(row+1,col+1)};
                for(int first=0;first<4;++first) for(int second=first;second<4;++second) {
                    if (faces) lower_band.add(lower_ids[first],lower_ids[second],lower_block[first][second]);
                    else trial_band.add(trial_ids[first],trial_ids[second],trial_block[first][second]);
                }
            }
        }
        if(direct) {
            const int negative=faces ? lower_band.inertia() : trial_band.inertia();
            if (faces) std::cout<<"lower size "<<lower_size<<" negative "<<negative<<" positive "<<lower_size-negative<<'\n';
            else std::cout<<"negative trial size "<<trial_size<<" negative "<<negative<<" positive "<<trial_size-negative<<'\n';
            case_record::output()->close();
        } else { lower.close(); trial.close(); }
    }
};
}
