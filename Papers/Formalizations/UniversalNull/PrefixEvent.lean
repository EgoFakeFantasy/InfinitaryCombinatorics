import Formalizations.UniversalNull.PrefixBits
import Formalizations.UniversalNull.PrefixDisjoint
import Formalizations.UniversalNull.PrefixRemainder

/-! Each tuple cylinder is a nonempty clopen event in Cantor space.
The key k is represented by k initial ones and the next bit zero. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}

variable {A B C E F G H I J K L S U W Y v u z : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs

open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
variable {N O e o : M.Domain}

section
variable (M : Structure.{u})
set_predicate Read_d / read_m (C J o e m E x) in M :=
  ⟪∀ c ∈ C, ∀ k i a y, tile_sat_l(c,k,i,a) → entry_sat_l(c,y,E) →
    (∀ j ∈ k, ∀ u, bit_sat_l(J,c,j,o,u) → u ∈ x) ∧
    (∀ u, bit_sat_l(J,c,k,o,u) → u ∉ x) ∧
    ∀ j ∈ m, ∀ u, bit_sat_l(J,c,j,e,u) → (j ∈ y ↔ u ∈ x)⟫

set_predicate Event_d / event_m (P C J o e m E Y) in M :=
  ⟪∀ x, x ∈ Y ↔ x ∈ P ∧ Read_d(C,J,o,e,m,E,x)⟫
end

include Z in
theoremₛ event (P C J o e m E : M.Domain) :
    ∃ Y, Event_d M P C J o e m E Y := by
  obtainₛ Y,cut := ⟪x ∈ P | read_sat_l(C,J,o,e,m,E,x)⟫
  exact ⟨Y,cut⟩

theoremₛ event_clopen (hw : M.IsOmega w) (fin : Finite_d pairs w C)
    (grid : Bits_d M w C J o e) (hN : M.mem N w) (lay : Layout_d M P n N C)
    (hm : M.mem m w) (ev : Event_d M P C J o e m E Y) : Clopen_d M w P Y := by
  obtain_dep ⟨u,hu,ku⟩ := bit_bound Z hw fin grid hN o grid.1
  obtain_dep ⟨v,hv,bv⟩ := bit_bound Z hw fin grid hm e grid.2.1
  obtain_dep ⟨l,hl,ul,vl⟩ := join_nat Z hw hu hv
  refine ⟨fun x h => ((ev x).mp h).1,l,hl,?_⟩
  intro x hx z hz xz
  refine (ev z).mpr ⟨hz,?_⟩
  intro c hc k i a y ct cy
  have kn := (source lay hc ct).1
  obtain ⟨ones,stop,payload⟩ := ((ev x).mp hx).2 c hc k i a y ct cy
  have key j (hj : M.mem j N) t (bit : Bit_d M J c j o t) :=
    xz t (ul t (ku c hc j hj t bit))
  exact ⟨fun j hj t bit => (key j (((hw.isOrdinal kp).mem hN).transitive k kn j hj) t bit).mp
      (ones j hj t bit),
    fun t bit tz => stop t bit ((key k kn t bit).mpr tz),
    fun j hj t bit => (payload j hj t bit).trans (xz t (vl t (bv c hc j hj t bit)))⟩

theoremₛ event_nonempty (hw : M.IsOmega w) (power : pow P w)
    (grid : Bits_d M w C J o e) (hN : M.mem N w) (lay : Layout_d M P n N C)
    (hm : M.mem m w) (fn : M.IsSetFunctionFromTo pairs E C P)
    (ev : Event_d M P C J o e m E Y) : ∃ x, M.mem x Y := by
  obtainₛ x,cut := ⟪u ∈ w | ∃ c ∈ C, ∃ k i a y, tile_sat_l(c,k,i,a) ∧ entry_sat_l(c,y,E) ∧
    ((∃ j ∈ k, bit_sat_l(J,c,j,o,u)) ∨ (∃ j ∈ m, j ∈ y ∧ bit_sat_l(J,c,j,e,u)))⟫
  have hw' c (hc : M.mem c C) j (hj : M.mem j w) b (hb : M.mem b w) u (bit : Bit_d M J c j b u) :
      M.mem u w := by
    obtain_dep ⟨v,hv,bv⟩ := grid.2.2.2.1 c hc j hj b hb
    exact (grid.2.2.2.2.1 c j b v u bv bit) ▸ hv
  have wo := hw.isOrdinal kp
  have same := grid.2.2.2.2.2
  refine ⟨x,(ev x).mpr ⟨(power x).mpr (fun u h => ((cut u).mp h).1),?_⟩⟩
  intro c hc k i a y ct cy
  have hk := wo.transitive N hN k (source lay hc ct).1
  refine ⟨?_,?_,?_⟩
  · intro j hj u bit
    exact (cut u).mpr ⟨hw' c hc j (wo.transitive k hk j hj) o grid.1 u bit,
      c,hc,k,i,a,y,ct,cy,.inl ⟨j,hj,bit⟩⟩
  · intro u bit ux
    obtain_dep ⟨_,d,_,l,r,b,v,dt,_,on'⟩ := (cut u).mp ux
    rcases on' with ⟨j,hj,bj⟩ | ⟨j,_,_,bj⟩
    · obtain ⟨rfl,rfl,_⟩ := same c k o d j o u bit bj
      obtain ⟨rfl,_,_⟩ := tile_unique ct dt
      exact KP.mem_irrefl_d kp k hj
    exact grid.2.2.1 (same c k o d j e u bit bj).2.2
  intro j hj u bit
  refine ⟨fun jy => (cut u).mpr ⟨hw' c hc j (wo.transitive m hm j hj) e grid.2.1 u bit,
    c,hc,k,i,a,y,ct,cy,.inr ⟨j,hj,jy,bit⟩⟩,?_⟩
  intro ux
  obtain_dep ⟨_,d,_,l,r,b,v,_,dv,on'⟩ := (cut u).mp ux
  rcases on' with ⟨s,_,bs⟩ | ⟨s,_,sv,bs⟩
  · exact (grid.2.2.1 (same d s o c j e u bs bit).2.2).elim
  obtain ⟨rfl,rfl,_⟩ := same c j e d s e u bit bs
  exact (fn.1.2 c v y dv cy) ▸ sv

theoremₛ event_positive (hw : M.IsOmega w) (power : pow P w)
    (cl : Clopen_d M w P Y) (has : ∃ x, M.mem x Y) : ¬ Null_d pairs w P Y := by
  obtain_dep ⟨x,hx⟩ := has
  obtain_dep ⟨m,hm,dec⟩ := cl.2
  obtain_dep ⟨U,cyl⟩ := tube Z P m x
  exact fun null => tube_positive Z hw power hm cyl (CantorMass.null_sub Z null
    (fun y h => dec x hx y ((cyl y).mp h).1 ((cyl y).mp h).2))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
