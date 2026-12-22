import Formalizations.UniversalNull.PrefixJoin

/-! Tail tests for the simultaneous action. Each test uses the same
level and one spatial map on all coordinates. Its events are images of
concrete random cylinders attached to finite word patterns. -/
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

open InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
variable {A₁ S₁ z₁ A₂ S₂ z₂ H₁ H₂ D₂ V₂ q₁ W₁ W₂ W₃ G₁ R₁ : M.Domain}

variable {ψ : M.Domain}
section
variable (K₀ : kpair_convention_l.Interpretation M)
set_predicate Eligible_d / eligible_m (w P D C J o e I a F ψ H i g y) in M using K₀ :=
  ⟪∃ m ∈ w, i ⊆ m ∧ a ⊆ m ∧ ∃ E, pattern_sat_l(P,C,I,a,m,E) ∧
    (∃ f ∈ F, entry_sat_l(f,g,ψ) ∧ sends_sat_l(w,P,C,E,m,f)) ∧
    ∃ x, boxVal_sat_l(w,P,D,C,J,o,e,m,E,x) ∧ entry_sat_l(x,y,H)⟫

set_predicate Tests_d / tests_m (w P D C J o e I a F ψ H G B L) in M using K₀ :=
  ⟪∀ R, R ∈ L ↔ (∀ t ∈ R, ∃ g y, kpair_sat_l(t,g,y)) ∧ ∃ i ∈ w,
    ∀ g y, entry_sat_l(g,y,R) ↔ g ∈ G ∧ y ∈ B ∧ Eligible_d(w,P,D,C,J,o,e,I,a,F,ψ,H,i,g,y)⟫
end

theoremₛ tests (w P D C J o e I a F ψ H G B : M.Domain) (hw : M.IsOmega w) :
    ∃ L, Tests_d pairs w P D C J o e I a F ψ H G B L ∧ ∃ R, M.mem R L := by
  obtainₛ Q,un := ⟪G ∪ B⟫
  obtainₛ K,qq := ⟪Q × Q⟫ using pairs
  obtainₛ L,cut := ⟪R ∈ 𝒫(K) | (∀ t ∈ R, ∃ g y, kpair_sat_l(t,g,y)) ∧ ∃ i ∈ w,
    ∀ g y, entry_sat_l(g,y,R) ↔ g ∈ G ∧ y ∈ B ∧ eligible_sat_l(w,P,D,C,J,o,e,I,a,F,ψ,H,i,g,y)⟫ using pairs
  have spec : Tests_d pairs w P D C J o e I a F ψ H G B L := by
    intro R
    refine (cut R).trans ⟨And.right,?_⟩
    intro h
    refine ⟨?_,h⟩
    obtain_dep ⟨rel,i,_,read⟩ := h
    intro t ht
    obtain_dep ⟨g,y,ty⟩ := rel t ht
    obtain ⟨hg,hy,_⟩ := (read g y).mp ⟨t,ty,ht⟩
    exact (qq t).mpr ⟨g,(un g).mpr (.inl hg),y,(un y).mpr (.inr hy),ty⟩
  refine ⟨L,spec,?_⟩
  obtain_dep ⟨i,_,hi⟩ := hw.1.1
  obtainₛ R,rel,graph := ⟪g,y ∈ Q | g ∈ G ∧ y ∈ B ∧
    eligible_sat_l(w,P,D,C,J,o,e,I,a,F,ψ,H,i,g,y)⟫ using pairs
  exact ⟨R,(spec R).mpr ⟨rel.1,i,hi,fun g y => (graph g y).trans
    ⟨fun p => p.2.2,fun p => ⟨(un g).mpr (.inl p.1),(un y).mpr (.inr p.2.1),p⟩⟩⟩⟩

variable (M : Structure.{u}) in
set_predicate ExtendsAction_d / extendsAction_m (F r H G ψ) in M :=
  ⟪∀ f ∈ F, ∀ h, entry_sat_l(f,h,r) → ∃ g ∈ G, entry_sat_l(f,g,ψ) ∧
    ∀ q U v x, entry_sat_l(q,U,h) → entry_sat_l(q,v,H) → entry_sat_l(U,x,H) → entry_sat_l(v,x,g)⟫

theoremₛ run (hw : M.IsOmega w) (power : pow P w)
    (src : BooleanZF.Cba_d pairs A S z) (big : BooleanZF.Cba_d pairs A₁ S₁ z₁)
    (left : BooleanZF.Cbh_d pairs A S z A₁ S₁ z₁ H₁)
    (random : Full_d pairs w P D₂ V₂) (reg : Regular_d M D₂ V₂ A₂ S₂ z₂)
    (right : BooleanZF.Cbh_d pairs A₂ S₂ z₂ A₁ S₁ z₁ H₂)
    (fin : Finite_d pairs w C) (grid : Bits_d M w C J o e)
    (hN : M.mem N w) (lay : Layout_d M P n N C) (ha : M.mem a w)
    (fn : M.IsSetFunctionFromTo pairs I C P)
    (box : BoxVal_d pairs w P D₂ C J o e a I W₂)
    (uni : Uniform_d pairs w P A S F G r q C I a W)
    (ext : ExtendsAction_d M F r H₁ G₁ ψ)
    (spec : Tests_d pairs w P D₂ C J o e I a F ψ H₂ G₁ A₁ L)
    (qq : ent q q₁ H₁) (ww : ent W W₁ H₁) (vu : ent W₂ W₃ H₂)
    (meet : BooleanZF.Meet_d pairs A₁ S₁ W₃ W₁ t) :
    Compression.Runs_d M A₁ S₁ G₁ L q₁ t := by
  intro R hr b hb upper
  obtain_dep ⟨_,i,hi,read⟩ := (spec R).mp hr
  obtain_dep ⟨m,hm,im,am⟩ := join_nat Z hw hi ha
  obtain_dep ⟨d,imp⟩ := big.imp W₁ b (left.function.output_mem_of_pairMember ww) hb
  apply (imp.adjoint_l pairs big.order (right.function.output_mem_of_pairMember vu) meet).mp
  apply image_join Z hw power random reg fin grid hN lay ha fn box hm am right vu imp.1
  intro E pat u y val uy
  obtain_dep ⟨f,hf,h,_,U,hu,fh,qu,wu,send⟩ := uni m hm am E pat.1
  obtain_dep ⟨g,hg,fg,law⟩ := ext f hf h fh
  obtain_dep ⟨x,hx,ux⟩ := left.function.2.2 U hu
  have hy := right.function.output_mem_of_pairMember uy
  have gy := (read g y).mpr ⟨hg,hy,m,hm,im,am,E,pat,⟨f,hf,fg,send⟩,u,val,uy⟩
  have wx := left.toBh_d.mono_l pairs src.toBoolean_d big.toBoolean_d ww ux wu
  apply (imp.2 y hy).mpr
  intro l cut
  obtain ⟨ly,lw⟩ := BooleanZF.meet_bounds_d pairs big.order cut
  exact upper g hg x hx y hy (law q U q₁ x qu qq ux) gy l cut.1
    (big.order.trans l W₁ x cut.1 (left.function.output_mem_of_pairMember ww) hx lw wx) ly

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
