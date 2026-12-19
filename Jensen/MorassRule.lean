import MorassDirectLimit

/-! # Admissible rows and their dependence on earlier cells

The recursion at h reads just the cells indexed below h. At a
successor it also honors any available cut from the prescribed set.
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

set_predicate GoodRow_d / goodRow_m (κ R D h w A) in M :=
  ⟪w ∈ κ ∧ Row_d(D,h,w,A) ∧ Includes_d(D,h,A) ∧
    ∀ i, Formula.satisfies_isSuccessor_iff(h,i) → ∀ u B, Cell_d(D,i,u,B) →
      ∃ d g, Chosen_d(R,i,u,d) ∧ rd_entry0_sat_l(i,g,A) ∧ Fixed_d(d,g) ∧
        rd_entry0_sat_l(d,u,g)⟫

theoremₛ GoodRow_d.change (r : GoodRow_d κ R D h w A)
    (same : ∀ i, M.mem i h → ∀ v B, Cell_d E i v B ↔ Cell_d D i v B) :
    GoodRow_d κ R E h w A :=
  ⟨r.1,r.2.1.change same,r.2.2.1.change same,
    fun i s v B c => r.2.2.2 i s v B ((same i s.predecessor_mem _ _).mp c)⟩

theoremₛ GoodRow_d.recode (r : GoodRow_d κ R D h w A) (o : M.IsOrdinal h)
    (e : ∀ i, M.mem i h → ∀ f, Rd_entry_d i f B ↔ Rd_entry_d i f A) :
    GoodRow_d κ R D h w B := by
  refine ⟨r.1,r.2.1.recode o e,r.2.2.1.recode e,?_⟩
  intro i s u C c
  obtain ⟨d,g,b,m,l⟩ := r.2.2.2 i s u C c
  exact ⟨d,g,b,(e _ s.predecessor_mem _).mpr m,l⟩

theoremₛ first_row (D h : M.Domain) (base : Base Z ω κ)
    (zero : ∀ i, ¬ M.mem i h) (R : M.Domain) :
    ∃ w A, GoodRow_d κ R D h w A := by
  obtain ⟨e,l,F,z,s,st,c,width,_⟩ := base.start
  have eq := Z.1.eq_of_same_members e h fun i =>
    ⟨fun a => (z i a).elim,fun a => (zero i a).elim⟩
  subst e
  exact ⟨l,h,width _ s.predecessor_mem _ _ c,
    (st.row s.predecessor_mem c).change (fun _ m => (zero _ m).elim),
    fun _ m => (zero _ m).elim,fun _ t => (zero _ t.predecessor_mem).elim⟩

theoremₛ Stage.next_row (ctx : Stage Z D h) (base : Base Z ω κ)
    (s : M.SuccessorOf h k) (width : NarrowLevels_d D h κ) (inc : Inclusions_d D h) (R : M.Domain) :
    ∃ w A, GoodRow_d κ R D h w A := by
  obtain ⟨u,B,c⟩ := ctx.cell s.predecessor_mem
  have choose : ∃ d, Chosen_d R k u d := by
    by_cases ex : ∃ x, M.mem x u ∧ Rd_entry_d k x R
    · obtain ⟨x,xu,a⟩ := ex
      exact ⟨x,xu,fun _ => a⟩
    obtain ⟨d,du⟩ := (ctx.row s.predecessor_mem c).2.1
    exact ⟨d,du,fun a => (ex a).elim⟩
  obtain ⟨d,cut⟩ := choose
  obtain ⟨w,wk,f,g,b⟩ := base.split (width _ s.predecessor_mem _ _ c) cut.1
  have sp : Splicing Z D h k d u w f g := ⟨ctx,s,⟨B,c⟩,b⟩
  obtain ⟨A,row,read⟩ := sp.build
  refine ⟨w,A,wk,row,sp.includes inc read,?_⟩
  intro i t v C e
  have ki : k = i := by
    rcases pred_cases Z t s.predecessor_mem with eq|lt
    · exact eq
    rcases pred_cases Z s t.predecessor_mem with eq|gt
    · exact eq.symm
    exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ ((ctx.ord.mem s.predecessor_mem).transitive _ gt _ lt)).elim
  subst i
  obtain ⟨rfl,_⟩ := ctx.diag.1.eq s.predecessor_mem e c
  exact ⟨d,g,cut,(read _ _).mpr (.inl ⟨rfl,.inr rfl⟩),b.low,b.jump⟩

theoremₛ Limit.direct_row (ctx : Limit Z D h) (base : Base Z ω κ)
    (hk : M.mem h κ) (width : NarrowLevels_d D h κ) (inc : Inclusions_d D h)
    (R : M.Domain) : ∃ w A, GoodRow_d κ R D h w A := by
  obtain ⟨w,wk,union⟩ := ctx.union_width base hk width inc
  obtain ⟨A,row,a⟩ := union.build
  refine ⟨w,A,wk,row,a,?_⟩
  intro i s
  obtain ⟨j,jh,ij⟩ := ctx.lim.2.2 _ s.predecessor_mem
  rcases pred_cases Z s jh with rfl|ji
  · exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ ij).elim
  exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ ((ctx.ord.mem jh).transitive _ ij _ ji)).elim

end InfinitaryCombinatorics.Jensen.Morass
