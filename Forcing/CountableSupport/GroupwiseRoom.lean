import Groupwise
import YesMetaZFC.SetTheory.Combinatorics.IntervalWindow

/-! Packing blocks so that any window governed by g meets at most one packet. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Characteristics.Groupwise
open YesMetaZFC.SetTheory.Combinatorics

variable {w k P B X Y f g i j n m a b z s t D F H A L E R Q U V N d γ α β T v x y u c e r h l μ δ C : M.Domain}

section
variable (M : Structure.{u})

private set_predicate Room_d / room_m (X g x y) in M :=
  ⟪∃ a ∈ X, ∃ b ∈ X, x ∈ a ∧ a ∈ b ∧ b ∈ y ∧
    ∀ n ∈ b, ∀ c, entry_sat_l(n,c,g) → c ∈ y⟫

/-- The packet at index i lies inside the ith interval [x,y).
No window [n,g(n)] hitting this packet can reach the next interval. -/
set_predicate Packet_d / packet_m (g A i t) in M :=
  ⟪∃ j x y, Formula.satisfies_isSuccessor_iff(j,i) ∧
    entry_sat_l(i,x,A) ∧ entry_sat_l(j,y,A) ∧ t ∉ x ∧ t ∈ y ∧
    ∀ n c, t ∉ n → entry_sat_l(n,c,g) → c ∈ y⟫

end

private theoremₛ room (hw : M.IsOmega w) (big : InfiniteReal_d M w X)
    (fn : M.IsSetFunctionFromTo pairs g w w) :
    ∃ h, M.IsSetFunctionFromTo pairs h w w ∧ ∀ x y, Entry_d M x y h → Room_d M X g x y := by
  obtain_dep ⟨f,ff,inc,maj⟩ := ev_major_l pairs Z hw fn
  let ρ := ((Definable.nilEnv w).push X).push g
  let φ : BinarySchema 2 := {
    code := closedₛ room_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel x y : φ.denote ρ x y ↔ Room_d M X g x y :=
    readₛ room_sat_l M Z.1 ((ρ.push x).push y)
      (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨h,fh,read⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := w) (by
    intro x hx
    obtain_dep ⟨a,ha,xa⟩ := big.2 x hx
    obtain_dep ⟨b,hb,ab⟩ := big.2 a (big.1 a ha)
    obtain_dep ⟨m,hm,bm⟩ := ff.2.2 b (big.1 b hb)
    obtain_dep ⟨y,hy,by',my⟩ := above_two Z hw (big.1 b hb) hm
    refine ⟨y,hy,(rel x y).mpr ⟨a,ha,b,hb,xa,ab,by',?_⟩⟩
    intro n nb c nc
    obtain_dep ⟨t,_,nt⟩ := ff.2.2 n (fn.input_mem_of_pairMember nc)
    exact ((hw.isOrdinal kp).mem hy).transitive m my c
      (ev_ord_le_lt_l ((hw.isOrdinal kp).mem hm) (maj n c t nc nt) (inc n b t m nb nt bm)))
  exact ⟨h,fh,fun x y e => (rel x y).mp (read x y e)⟩

/-- The packets indexed by any infinite set include whole blocks
of the original partition at arbitrarily late positions. -/
theoremₛ packets (hw : M.IsOmega w) (big : InfiniteReal_d M w X)
    (fn : M.IsSetFunctionFromTo pairs g w w) :
    ∃ A, M.IsSetFunctionFromTo pairs A w w ∧ Ev_incr_d pairs A ∧
      ∀ I, InfiniteReal_d M w I → ∃ Y, InfiniteReal_d M w Y ∧ ContainsBlocks_d M w X Y ∧
        ∀ t, M.mem t Y → ∃ i, M.mem i I ∧ Packet_d M g A i t := by
  obtain_dep ⟨h,fh,read⟩ := room Z hw big fn
  obtain_dep ⟨A,seq⟩ := ev_boundaries_l pairs Z hw fh
  refine ⟨A,seq.1,seq.2.1,fun I hi => ?_⟩
  obtainₛ Y,mem := ⟪t ∈ w | ∃ i ∈ I, packet_sat_l(g,A,i,t)⟫
  have o := hw.isOrdinal kp
  have hit : ContainsBlocks_d M w X Y := by
    intro n hn
    obtain_dep ⟨i,ii,ni⟩ := hi.2 n hn
    obtain_dep ⟨j,sj,hj⟩ := hw.1.2 i (hi.1 i ii)
    obtain_dep ⟨x,hx,ix⟩ := seq.1.2.2 i (hi.1 i ii)
    obtain_dep ⟨y,hy,jy⟩ := seq.1.2.2 j hj
    obtain_dep ⟨m,_,xm⟩ := fh.2.2 x hx
    obtain_dep ⟨a,ha,b,hb,xa,ab,bm,gap⟩ := read x m xm
    have my := seq.2.2.2 i j x y sj ix jy x m (.inr rfl) xm
    have nx := ev_lt_ord_le_l (o.mem hx) ni (ev_boundaries_cofinal_l pairs zf hw seq i x ix)
    refine ⟨a,ha,b,hb,(o.mem (big.1 a ha)).transitive x xa n nx,ab,?_⟩
    intro t tb ta
    refine (mem t).mpr ⟨o.transitive b (big.1 b hb) t tb,i,ii,j,x,y,sj,ix,jy,
      fun tx => ta ((o.mem (big.1 a ha)).transitive x xa t tx),
      (o.mem hy).transitive b ((o.mem hy).transitive m my b bm) t tb,?_⟩
    intro l c tl lc
    have lb : M.mem l b := by
      rcases o.compare_eq_l Z.1 (fn.input_mem_of_pairMember lc)
        (o.transitive b (big.1 b hb) t tb) with eq | lt | gt
      · exact eq.symm ▸ tb
      · exact (o.mem (big.1 b hb)).transitive t tb l lt
      exact (tl gt).elim
    exact (o.mem hy).transitive m my c (gap l lb c lc)
  refine ⟨Y,⟨fun t ht => ((mem t).mp ht).1,?_⟩,hit,fun t ht => ((mem t).mp ht).2⟩
  intro n hn
  obtain_dep ⟨a,_,b,_,na,ab,into⟩ := hit n hn
  exact ⟨a,into a ab (KP.mem_irrefl_d kp a),na⟩

end Characteristics.Groupwise
end InfinitaryCombinatorics.CountableSupport
