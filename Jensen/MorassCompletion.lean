import MorassAppend

/-! # Attaching the terminal level

Only the levels strictly below κ occur in the input. The family of
paths need not carry a prescribed enumeration or rank, and no map
into the final row is part of the input.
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

set_predicate NarrowLevels_d / narrowLevels_m (D h κ) in M :=
  ⟪∀ j ∈ h, ∀ u B, Cell_d(D,j,u,B) → u ∈ κ⟫

theoremₛ family_line (Z : M.Models ZF) (l : M.IsLimitOrdinal h)
    (d : Diagram_d D h) (a : Family_d D h P) : Line Z D h P := by
  obtain ⟨ne,path,closed,cmp,min⟩ := a
  exact ⟨⟨⟨l.1,d⟩,l⟩,ne,fun {_} m => path _ m,
    fun {_ _} m => closed _ _ m,fun {_ _} m n => cmp _ m _ n,min⟩

theoremₛ Line.advance (ctx : Line Z D h P) (base : Base Z ω κ)
    (hk : M.mem h κ) (width : NarrowLevels_d D h κ) (r : Room_d D h P)
    (size : Few_d (pairs Z) κ Q) (sub : M.MemberSubset Q P)
    (cof : ∀ p, M.mem p P → ∃ q, M.mem q Q ∧ UnderPath_d D p q)
    (s : M.SuccessorOf l h) :
    ∃ E w A, Append_d D h E w A ∧ Stage Z E l ∧ NarrowLevels_d E l κ := by
  obtain ⟨T,w,b⟩ := ctx.enumerate
  have wk := b.small_width base hk width size sub cof
  obtain ⟨A,row,_⟩ := (show Extension Z D h P T w from ⟨b,r⟩).build
  obtain ⟨E,a⟩ := append_row Z D h w A
  refine ⟨E,w,A,a,a.stage ctx.toStage row s,?_⟩
  intro j jl u B c
  rcases pred_cases Z s jl with rfl|jh
  · exact ((a.2 _ _).mp c).1.symm ▸ wk
  exact width _ jh _ _ ((a.1 _ jh _ _).mp c)

theoremₛ Line.complete (ctx : Line Z D κ P)
    (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (width : NarrowLevels_d D κ κ) (r : Room_d D κ P)
    (big : ¬ M.CardinalLessOrEqual (pairs Z) P κ) :
    ∃ E A, Append_d D κ E θ A ∧ Simplified_d (pairs Z) κ θ E := by
  obtain ⟨T,w,b⟩ := ctx.enumerate
  obtain rfl := b.terminal base ht width big
  obtain ⟨A,row,_⟩ := (show Extension Z D κ P T w from ⟨b,r⟩).build
  obtain ⟨E,a⟩ := append_row Z D κ w A
  obtain ⟨l,_,s⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) ctx.ord
  exact ⟨E,A,a,(a.stage ctx.toStage row s).diag.simplified base s
    (fun j jk _ _ c => width _ jk _ _ ((a.1 j jk _ _).mp c)) a.last⟩

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Completion_d / completion_m () in M using I :=
  ⟪∀ ω κ θ D P, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → hartogs_sat_l(θ,κ) →
    Diagram_d(D,κ) → NarrowLevels_d(D,κ,κ) → Family_d(D,κ,P) → Room_d(D,κ,P) →
    ¬ Formula.satisfies_cardinalLessOrEqual_iff(P,κ) →
    ∃ E A, Append_d(D,κ,E,θ,A) ∧ Simplified_d(κ,θ,E)⟫

def completion : Sentence := ⟨completion_m,completion_m_freeClosed⟩

theoremₛ completion_models (H : M.Models ZFC) : M.SatisfiesSentence completion := by
  let Z := ZFC.models_zf_l H
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (completion_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ θ D P hw wk reg ht d width a room big
  have b : Base Z ω κ := ⟨H,hw,wk,reg⟩
  exact (family_line Z b.lim d a).complete b ht width room big

theoremₛ completion_derives : Derives ZFC completion :=
  of_models (.zf .extensionality) fun _ => completion_models

theoremₛ completion_in_L_derives : Derives ZF (inL completion) :=
  in_L _ fun _ h => completion_models (js_zfc_l (lZF h) (h.2 _ .constructible))

end InfinitaryCombinatorics.Jensen.Morass
