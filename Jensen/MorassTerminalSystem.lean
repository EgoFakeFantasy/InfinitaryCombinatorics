import MorassHullMaps

/-! # A simultaneous system of hulls for all labels below κ⁺

The same level, archive, and injection relation work at every
label. The predecessor capture bounds also work off the club.
The embeddings into a common lower morass diagram are a separate
construction.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Morass
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

set_predicate Compares_d / compares_m (κ L X Y i l) in M :=
  ⟪∀ V W N R j k,
    Transitions.iso_sat(X,V,j) → Transitions.iso_sat(Y,W,k) →
    Respects_d(j,L,N) → Respects_d(k,L,R) →
    FixedBy_d(j,i) → FixedBy_d(k,l) → rd_entry0_sat_l(κ,i,j) → rd_entry0_sat_l(κ,l,k) →
    ∃ f, Comparison_d(V,W,j,k,f) ∧ Product_d(j,f,k) ∧
      FixedBy_d(f,i) ∧ rd_entry0_sat_l(i,l,f) ∧ Respects_d(f,N,R) ∧
      ∀ x y u v, rd_entry0_sat_l(x,u,f) → rd_entry0_sat_l(y,v,f) →
        (Same_d(x,y) ↔ Same_d(u,v)) ∧ (x ∈ y ↔ u ∈ v)⟫

theoremₛ compares (Z : M.Models ZF) (κ L : M.Domain)
    (xy : M.MemberSubset X Y) (il : M.MemberSubset i l) : Compares_d κ L X Y i l := by
  intro V W N R j k a b s t ji kl kj kk
  obtain ⟨f,c⟩ := comparison_ex Z a b xy
  exact ⟨f,c,c.product a,fun x m => (c.2 _ _).mpr ⟨x,ji x m,kl x (il x m)⟩,
    (c.2 _ _).mpr ⟨κ,kj,kk⟩,c.preserves a b s t⟩

variable (I : kpair_convention_l.Interpretation M) in
set_predicate TerminalSystem_d / terminalSystem_m () in M using I :=
  ⟪∀ ω κ θ, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → hartogs_sat_l(θ,κ) →
    ∃ A U L B W E G, θ ∈ U ∧ κ ∈ U ∧ G ∈ U ∧ InjectionTable_d(κ,θ,G) ∧
      Level_d(A,U,L,B,W,E) ∧
      (∀ V N D R F, Level_d(A,V,N,D,R,F) ↔ Node_d(ω,U,V,N,D,R,F)) ∧
      (∀ β ∈ θ, ∃ p C, LabelParameters_d(κ,G,β,p) ∧ Oc_club_d(κ,C) ∧
        (∀ i ∈ C, HullChart_d(ω,κ,A,U,L,B,E,p,i)) ∧
        (∀ i ∈ κ, ∃ X, TerminalHull_d(U,B,E,κ,G,β,i,X) ∧ β ∈ X ∧ Few_d(κ,X)) ∧
        ∀ α ∈ β, ∃ y ∈ κ, ∀ i X, y ∈ i → TerminalHull_d(U,B,E,κ,G,β,i,X) → α ∈ X) ∧
      ∀ α β i j X Y, TerminalHull_d(U,B,E,κ,G,α,i,X) →
        TerminalHull_d(U,B,E,κ,G,β,j,Y) → Incl_d(i,j) → α ∈ Y → Incl_d(X,Y) ∧ Compares_d(κ,L,X,Y,i,j)⟫

def terminalSystem : Sentence := ⟨terminalSystem_m,terminalSystem_m_freeClosed⟩

theoremₛ terminalSystem_models (H : M.Models ZFL) : M.SatisfiesSentence terminalSystem := by
  let Z := lZF H
  rw [Structure.satisfiesSentence_iff]
  intro f
  let ρ : Env M 0 := ⟨Fin.elim0,f⟩
  have chart := (clubCharts_sat_l (pairs Z) Z.1 ρ).mp
    ((Structure.satisfiesSentence_iff _ _).mp (clubCharts_models H) f)
  apply (terminalSystem_sat_l (pairs Z) Z.1 ρ).mpr
  intro ω κ θ hw wk reg ht
  have base : Base Z ω κ := ⟨js_zfc_l Z (H.2 _ .constructible),hw,wk,reg⟩
  obtain ⟨G,table⟩ := injection_table Z ht
  obtainₛ T, pair := ⟪{θ,G}⟫
  obtain ⟨A,U,L,B,W,E,tu,ku,src,rows,step⟩ := chart ω κ T hw wk reg
  have node := (rows _ _ _ _ _).mp src
  obtain ⟨_,layer⟩ := node.2.1
  have tr := layer.tr hw
  have θu := tr _ tu _ ((pair _).mpr (.inl rfl))
  have gu := tr _ tu _ ((pair _).mpr (.inr rfl))
  have arc : Archive Z ω U A := ⟨hw,tr,fun {_ _ _ _ _} => rows _ _ _ _ _⟩
  have good := arc.good src
  have read := node.2.2.2.2.reads hw tr good.well
  refine ⟨A,U,L,B,W,E,G,θu,ku,gu,table,src,rows,?_,
    fun _ _ _ _ _ _ a b ij m => ⟨a.nested b ij m,compares Z κ L (a.nested b ij m) ij⟩⟩
  intro β bt
  have bu := tr _ θu _ bt
  obtain ⟨p,fp,d⟩ := label_parameters Z hw κ G β
  have pu := d.sub ku gu bu
  obtain ⟨C,club,_,atRow⟩ := step p fp pu ((d _).mpr (.inl rfl))
  refine ⟨p,C,d,club,atRow,?_,fun _ ab => table.capture good read ku gu bu bt ab⟩
  intro i ik
  have data : SparseBasis Z ω U B W E := ⟨good.toBasis,good.sparseBase,good.sparseTop⟩
  obtain ⟨X,h⟩ := data.hull (sub_comp (base.ord.transitive _ ik) (tr _ ku)) pu pu
  exact ⟨X,⟨p,d,h⟩,h.2.1.2.1 _ ((d _).mpr (.inr (.inr rfl))),
    data.small_hull base (few_mem Z ik) fp fp h⟩

theoremₛ terminalSystem_derives : Derives ZFL terminalSystem :=
  of_models (.zf .extensionality) fun _ => terminalSystem_models

theoremₛ terminalSystem_in_L_derives : Derives ZF (inL terminalSystem) :=
  in_L _ fun _ => terminalSystem_models

end InfinitaryCombinatorics.Jensen.Morass
