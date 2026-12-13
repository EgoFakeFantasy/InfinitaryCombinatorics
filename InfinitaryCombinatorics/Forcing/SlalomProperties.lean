import InfinitaryCombinatorics.Forcing.Bounding

/-! Width-specific Laver and Sacks properties. Slaloms come from the
ground universe and catch at every coordinate below a single stronger
condition. See Fischer, Goldstern, Kellner and Shelah, Creature forcing and five
cardinal characteristics in Cichoń's diagram, p. 1083. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

open Localization Filter

variable {B : Type} [CompleteBooleanAlgebra B] {h : ℕ → ℕ}

def CapturedBelow (v : ℕ → ℕ → B) (h : ℕ → ℕ) (p : B) :=
  ∃ q ≤ p, q ≠ ⊥ ∧ ∃ s : Slalom (fun _ => ℕ) h,
    ∀ n, q ≤ event (v n) (· ∈ s.val n)

def SacksAt (B : Type) [CompleteBooleanAlgebra B] (h : ℕ → ℕ) :=
  ∀ v : ℕ → ℕ → B, PartitionName v → ∀ p : B, p ≠ ⊥ → CapturedBelow v h p

def LaverAt (B : Type) [CompleteBooleanAlgebra B] (h : ℕ → ℕ) :=
  ∀ v : ℕ → ℕ → B, PartitionName v → ∀ p : B, p ≠ ⊥ →
    ∀ f : ℕ → ℕ, (∀ n, p ≤ belowAt v n (f n)) → CapturedBelow v h p

theorem SacksAt.bounding (s : SacksAt B h) : OmegaBounding B := by
  intro v hv p hp
  obtain ⟨q,l,pos,t,cap⟩ := s v hv p hp
  refine ⟨q,l,pos,fun n => (t.val n).sup id,fun n => (cap n).trans ?_⟩
  exact iSup_le fun a => iSup_le fun ha =>
    le_iSup_of_le a (le_iSup_of_le (Finset.le_sup (f := id) ha) le_rfl)

theorem sacksAt_iff : SacksAt B h ↔ OmegaBounding B ∧ LaverAt B h := by
  constructor
  · exact fun s => ⟨s.bounding,fun v hv p hp _ _ => s v hv p hp⟩
  rintro ⟨b,l⟩ v hv p hp
  obtain ⟨q,qp,nz,f,hf⟩ := b v hv p hp
  obtain ⟨r,rq,pos,cap⟩ := l v hv q nz f hf
  exact ⟨r,rq.trans qp,pos,cap⟩

def SacksProperty (B : Type) [CompleteBooleanAlgebra B] :=
  ∀ h : ℕ → ℕ, (∀ n, 0 < h n) → Tendsto h atTop atTop → SacksAt B h

def LaverProperty (B : Type) [CompleteBooleanAlgebra B] :=
  ∀ h : ℕ → ℕ, (∀ n, 0 < h n) → Tendsto h atTop atTop → LaverAt B h

theorem sacks_iff : SacksProperty B ↔ OmegaBounding B ∧ LaverProperty B := by
  constructor
  · intro s
    exact ⟨(s Nat.succ Nat.succ_pos (tendsto_atTop_mono (fun n => Nat.le_succ n)
      tendsto_id)).bounding,fun h pos grow => (sacksAt_iff.mp (s h pos grow)).2⟩
  exact fun ⟨b,l⟩ h pos grow => sacksAt_iff.mpr ⟨b,l h pos grow⟩


end InfinitaryCombinatorics.Forcing
