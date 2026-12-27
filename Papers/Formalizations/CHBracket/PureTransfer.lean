import Formalizations.CHBracket.RelativeStitch
import Formalizations.CHBracket.GroundTransfer

/-!
# Pure transfer for all active faces at once

A leaf has its own Boolean event. In particular inactive leaves can
be assigned the top event. The stronger second tail can depend on
the selected row and the ground generic.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

variable {Γ : Type} [LinearOrder Γ] {D : Λ → Type} [∀ i, Inhabited (D i)]
  {E : Γ → Type} [∀ i, Inhabited (E i)] {s t u : WithTop Γ}

namespace Family
open Plan
variable {n : ℕ} {S T : Finset Γ} {g : Guard Γ} {p q r : Family D E ⊤}
  {w v : Γ → Word n} {k : Γ}

def face (p : Family D E ⊤) (S : Finset Γ) (a : Assignment S n) :=
  p.part S (full a)

theorem face_stamp (p : Family D E ⊤) (u : Γ → Word n) : p.face S (stamp S u) = p.part S u :=
  Family.ext rfl (funext fun _ => Plan.face_stamp _ _)

theorem face_le (p : Family D E ⊤) (a : Assignment S n) : p.face S a ≤ p :=
  Family.part_le _ _ _

end Family

namespace Hull
variable {κ : Cardinal.{0}} (M : Hull κ) [OrderBot (Stage κ)]

variable {n : ℕ} {S : Finset M.Later}

def Accomplishes (q : M.Star) (b : Assignment S n → Stage κ → M.C)
    (i : Stage κ) (p : P κ) : Prop :=
  ∃ t : M.Star, t.base = p ∧ Family.Pure (S,n) q t ∧ ∀ a, cone (t.face S a) ≤ b a i

variable [M.Prepared] [M.Basic] [M.Replacements] [M.Levels]

theorem pure_transfer (q : M.Star) (b : Assignment S n → Stage κ → M.C)
    (good : ∀ a, M.CodedEvent (b a)) (r : M.Star) (eq : r.base = q.base)
    (h : ∀ a, cone (⟨r,q.face S a,eq⟩ : M.Square ⊤) ≤ M.second (b a)) :
    cone r ≤ M.H (fun i => certified (M.Accomplishes q b i)) := by
  obtain ⟨F,leaves,finish⟩ := Family.assemble q S (n := n) (stamp S)
    (fun _ _ => stamp_eq) ⊥ (fun _ _ => bot_le)
  have e : r.base = (q.cut ⊥).base := eq
  have ready : F.Leaves (fun a (u : M.Star) => ∀ v : r.base = u.base,
      cone (⟨r,u,v⟩ : M.Square ⊤) ≤ M.second (b a)) := by
    refine leaves.mono ?_
    rintro _ _ ⟨w,rfl,rfl⟩ v
    have same : (⟨r,q.part S w,v⟩ : M.Square ⊤) = ⟨r,q.face S (stamp S w),eq⟩ :=
      Sync.ext rfl (Family.face_stamp q w).symm
    rw [same]
    exact h _
  refine (M.transfer F b good r e ready).trans (M.respects (Eventually.of_forall fun i => ?_))
  refine iSup_le fun p => iSup_le fun h => certify (D := M.Accomplishes q b i) ?_
  obtain ⟨y,hy,u⟩ := h
  obtain ⟨t,l,ey,all⟩ := finish (fun a => b a i) y u
  refine ⟨t,(congrArg Family.base ey).trans hy,l,fun a => ?_⟩
  have ok := all (full a)
  rw [stamp_full] at ok
  exact ok

end Hull

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
