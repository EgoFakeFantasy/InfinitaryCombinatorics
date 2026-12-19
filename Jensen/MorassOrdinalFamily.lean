import MorassRowSet

/-! # A set of ordinal charts with coherent comparison maps in L

Each label is the last value of charts at club many heights.
Every predecessor eventually appears in every chart ending at
that label. An occurrence at a later height determines a unique
increasing transition on the whole earlier domain.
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

set_predicate OrdinalFamily_d / ordinalFamily_m (κ θ R) in M :=
  ⟪(∀ β ∈ θ, ∃ C, Oc_club_d(κ,C) ∧ ∀ i ∈ C,
      ∃ F, rd_entry0_sat_l(i,F,R) ∧ EndsAt_d(F,β)) ∧
    (∀ β ∈ θ, ∀ α ∈ β, ∃ y ∈ κ, ∀ i F, y ∈ i → rd_entry0_sat_l(i,F,R) →
      EndsAt_d(F,β) → ∃ x, rd_entry0_sat_l(x,α,F)) ∧
    ∀ i F, rd_entry0_sat_l(i,F,R) → i ∈ κ ∧
      ∃ α ∈ θ, ∃ u ∈ κ, Arrow_d(u,θ,F) ∧ EndsAt_d(F,α) ∧
        (∀ x ∈ i, (Same_d(x,α) ∨ x ∈ α) → rd_entry0_sat_l(x,x,F)) ∧
        ((Same_d(κ,α) ∨ κ ∈ α) → rd_entry0_sat_l(i,κ,F)) ∧
        ∀ l H y, Incl_d(i,l) → rd_entry0_sat_l(l,H,R) → rd_entry0_sat_l(y,α,H) →
          ∃ v ∈ κ, Arrow_d(v,θ,H) ∧ ∃ f, Arrow_d(u,v,f) ∧ Product_d(f,H,F) ∧
            ∀ g, Arrow_d(u,v,g) → Product_d(g,H,F) → Same_d(f,g)⟫

theoremₛ LabelSet_d.transition (r : LabelSet_d θ κ U B E G R)
    (base : Base Z ω κ) (o : M.IsOrdinal θ) (m : Rd_entry_d i F R) :
    M.mem i κ ∧ ∃ α, M.mem α θ ∧ ∃ u, M.mem u κ ∧ Arrow_d u θ F ∧ EndsAt_d F α ∧
      (∀ x, M.mem x i → (x = α ∨ M.mem x α) → Rd_entry_d x x F) ∧
      ((κ = α ∨ M.mem κ α) → Rd_entry_d i κ F) ∧
      ∀ l H y, M.MemberSubset i l → Rd_entry_d l H R → Rd_entry_d y α H →
        ∃ v, M.mem v κ ∧ Arrow_d v θ H ∧ ∃ f, Arrow_d u v f ∧ Product_d f H F ∧
          ∀ g, Arrow_d u v g → Product_d g H F → f = g := by
  obtain ⟨ik,α,at',u,a⟩ := (r _ _).mp m
  have pos := a
  obtain ⟨_,_,_,_,fix,jump⟩ := pos
  refine ⟨ik,α,at',u,a.arrow.1,a.arrow.2,a.endpoint,fix,jump,?_⟩
  intro l H y il n p
  obtain ⟨_,_,bt,v,b⟩ := (r _ _).mp n
  exact ⟨v,b.arrow.1,b.arrow.2,a.factor b base o bt il p⟩

variable (I : kpair_convention_l.Interpretation M) in
set_predicate OrdinalRows_d / ordinalRows_m () in M using I :=
  ⟪∀ ω κ θ, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → hartogs_sat_l(θ,κ) →
      ∃ R, OrdinalFamily_d(κ,θ,R)⟫

def ordinalRows : Sentence := ⟨ordinalRows_m,ordinalRows_m_freeClosed⟩

theoremₛ ordinalRows_models (H : M.Models ZFL) : M.SatisfiesSentence ordinalRows := by
  let Z := lZF H
  rw [Structure.satisfiesSentence_iff]
  intro f
  let ρ : Env M 0 := ⟨Fin.elim0,f⟩
  have system := (terminalSystem_sat_l (pairs Z) Z.1 ρ).mp
    ((Structure.satisfiesSentence_iff _ _).mp (terminalSystem_models H) f)
  apply (ordinalRows_sat_l (pairs Z) Z.1 ρ).mpr
  intro ω κ θ hw wk reg ht
  have base : Base Z ω κ := ⟨js_zfc_l Z (H.2 _ .constructible),hw,wk,reg⟩
  obtain ⟨A,U,L,B,W,E,G,_,_,_,_,src,rows,step,_⟩ := system ω κ θ hw wk reg ht
  obtain ⟨_,layer⟩ := ((rows _ _ _ _ _).mp src).2.1
  have arc : Archive Z ω U A := ⟨hw,layer.tr hw,fun {_ _ _ _ _} => rows _ _ _ _ _⟩
  obtain ⟨R,r⟩ := label_set Z base.ord θ U B E G
  refine ⟨R,?_,?_,fun _ _ m => r.transition base ht.1 m⟩
  · intro β bt
    obtain ⟨_,C,d,c,a,_⟩ := step β bt
    refine ⟨C,c,?_⟩
    intro i ic
    obtain ⟨u,F,h⟩ := label_row base ht.1 bt arc d (a _ ic)
    exact ⟨F,(r _ _).mpr ⟨c.1.1 _ ic,β,bt,u,h⟩,h.endpoint⟩
  intro β bt α ab
  obtain ⟨_,_,_,_,_,_,capture⟩ := step β bt
  obtain ⟨y,yk,b⟩ := capture α ab
  refine ⟨y,yk,?_⟩
  intro i F yi m e
  obtain ⟨_,_,t,_,a⟩ := (r _ _).mp m
  obtain rfl := e.unique a.endpoint Z (ht.1.mem t)
  obtain ⟨X,g,_,c,_⟩ := a
  exact (c.2.2 α).mpr ⟨b i X yi g,.inr ab⟩

theoremₛ ordinalRows_derives : Derives ZFL ordinalRows :=
  of_models (.zf .extensionality) fun _ => ordinalRows_models

theoremₛ ordinalRows_in_L_derives : Derives ZF (inL ordinalRows) :=
  in_L _ fun _ => ordinalRows_models

end InfinitaryCombinatorics.Jensen.Morass
