import MorassTwoInstalled

/-! # Reading all gaps after a list of prescribed moves

The request at the target index of a reset names an input of the
original lower arrow. Repetitions and arbitrary ordering are allowed.
The values that remain in the original row are exactly those below
every requested input.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.MorassTwo
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Jensen.Fine (Same_d)
open InfinitaryCombinatorics.Jensen.Morass

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

variable {D' U' V' L' R' E' F' A' B' C' T' W' : M.Domain}


set_predicate InRun_d / morassTwoInRun_m (j k l) in M :=
  ⟪j ∈ l ∧ Le_d(l,k)⟫

set_predicate Pick_d / morassTwoPick_m (P l q) in M :=
  ⟪rd_entry0_sat_l(l,q,P) ∧ ∀ r, rd_entry0_sat_l(l,r,P) → Same_d(r,q)⟫

set_predicate ChosenCut_d / morassTwoChosenCut_m (P j k x) in M :=
  ⟪∃ l, InRun_d(j,k,l) ∧ rd_entry0_sat_l(l,x,P)⟫

set_predicate BeforeCuts_d / morassTwoBeforeCuts_m (P j k x) in M :=
  ⟪∀ q, ChosenCut_d(P,j,k,q) → x ∈ q⟫

set_predicate CutEffect_d / morassTwoCutEffect_m (P j k u s t) in M :=
  ⟪(∀ x, ArrowGap_d(t,x) ↔ ArrowGap_d(s,x) ∨ ChosenCut_d(P,j,k,x)) ∧
    ∀ x y, rd_entry0_sat_l(x,y,t) →
      (y ∈ u ↔ BeforeCuts_d(P,j,k,x)) ∧ (y ∈ u → rd_entry0_sat_l(x,y,s))⟫

theoremₛ InRun_d.elim_self (h : InRun_d j j l) (Z : M.Models ZF) (oj : M.IsOrdinal j) :
    False := KP.mem_irrefl_d (ZF.modelsKP Z) j (h.2.below oj h.1)

theoremₛ ChosenCut_d.step (Z : M.Models ZF) (lk : M.SuccessorOf l k) (ol : M.IsOrdinal l)
    (jl : M.mem j l) (cut : Pick_d P l q) :
    ChosenCut_d P j l x ↔ ChosenCut_d P j k x ∨ x = q := by
  constructor
  · rintro ⟨n,⟨jn,le⟩,nx⟩
    rcases le with rfl|nl
    · exact .inr (cut.2 _ nx)
    exact .inl ⟨_,⟨jn,(Le_d.pred Z lk).mp nl⟩,nx⟩
  rintro (⟨n,⟨jn,le⟩,nx⟩|rfl)
  · exact ⟨_,⟨jn,le.trans (.inr lk.predecessor_mem) ol⟩,nx⟩
  exact ⟨_,⟨jl,.inl rfl⟩,cut.1⟩

theoremₛ BeforeCuts_d.step (Z : M.Models ZF) (lk : M.SuccessorOf l k) (ol : M.IsOrdinal l)
    (jl : M.mem j l) (cut : Pick_d P l q) :
    BeforeCuts_d P j l x ↔ BeforeCuts_d P j k x ∧ M.mem x q := by
  have step := fun y => ChosenCut_d.step (x := y) Z lk ol jl cut
  exact ⟨fun h => ⟨fun _ u => h _ ((step _).mpr (.inl u)),h _ ((step _).mpr (.inr rfl))⟩,
    fun h y u => ((step _).mp u).elim (h.1 _) (fun e => e.symm ▸ h.2)⟩

theoremₛ CutEffect_d.initial (Z : M.Models ZF) (oj : M.IsOrdinal j)
    (arr : Arrow_d w u s) (P : M.Domain) : CutEffect_d P j j u s s := by
  have no {x} (h : ChosenCut_d P j j x) : False := by
    obtain ⟨_,l,_⟩ := h
    exact l.elim_self Z oj
  exact ⟨fun _ => ⟨Or.inl,fun h => h.elim id (fun r => (no r).elim)⟩,
    fun _ _ xy => ⟨⟨fun _ _ c => (no c).elim,fun _ => (arr.fn.bound_l xy).2⟩,fun _ => xy⟩⟩

theoremₛ CutEffect_d.next (eff : CutEffect_d P j k u s t) (Z : M.Models ZF)
    (lk : M.SuccessorOf l k) (ol : M.IsOrdinal l) (jl : M.mem j l)
    (cut : Pick_d P l q) (uv : M.MemberSubset u v)
    (at' : Arrow_d w v t) (ar : Arrow_d w z r) (push : Pushed_d t r q v) :
    CutEffect_d P j l u s r := by
  constructor
  · intro x
    rw [push.2.2.2 x,eff.1 x,ChosenCut_d.step Z lk ol jl cut,or_assoc]
    rfl
  intro x y xy
  have split := push.2.2.1 _ _ xy
  rw [BeforeCuts_d.step Z lk ol jl cut]
  have back (xq : M.mem x q) : Rd_entry_d x y t := by
    obtain ⟨_,e⟩ := at'.get (ar.fn.bound_l xy).1
    exact ar.eq (push.2.1 _ xq _ e) xy ▸ e
  refine ⟨⟨fun yu => ?_,fun h => (eff.2 _ _ (back h.2)).1.mpr h.1⟩,
    fun yu => (eff.2 _ _ (back (split.mp (uv _ yu)))).2 yu⟩
  have xq := split.mp (uv _ yu)
  exact ⟨(eff.2 _ _ (back xq)).1.mp yu,xq⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
