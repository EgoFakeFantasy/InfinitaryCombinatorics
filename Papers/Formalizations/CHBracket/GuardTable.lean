import Formalizations.CHBracket.LinkFusion
import Formalizations.CHBracket.RebaseTable

/-!
# Protected extensions commute with the first representation

The protected coordinates are a finite set in the new tail.
Their image at j is computed by projecting each coordinate at j.
No coordinates of the shared prefix are protected by this test.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

variable [OrderBot Λ] {Γ : Type} [LinearOrder Γ] [OrderBot Γ]
  {S T : Set Λ} {e : Λ → Γ} {p r : Iter Λ} {q t : Iter Γ}
open Plan

theorem Moves.protect (m : Moves p q S e) (n : Moves r t S e)
    {U : Finset Λ} (sub : (U : Set Λ) ⊆ S) (d : ℕ) :
    Plan.Pure (U,d) r p ↔ Plan.Pure (U.image e,d) t q := by
  constructor
  · intro h
    refine ⟨m.monotone n h.sub,fun y j hj => ?_⟩
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    rw [← m.change n h.sub (x := y ∘ e) (y := y) (fun _ _ => rfl) i (sub hi)]
    exact h.agree (y ∘ e) i hi
  intro h
  have l := (m.le_iff n).mp h.sub
  refine ⟨l,fun x i hi => ?_⟩
  obtain ⟨y,xy,_⟩ := m.into.fill x default
  rw [m.change n l xy i (sub hi),xy i (sub hi)]
  exact h.agree y _ (Finset.mem_image_of_mem _ hi)

namespace Hull
variable {κ : Cardinal.{0}} (M : Hull κ) [OrderBot (Stage κ)]
open Family Plan


def guards (g : Guard M.Later) : Finset M.W := g.1.image Subtype.val

def guardAt (g : Guard M.Later) (j : Stage κ) : Guard (Stage κ) :=
  ((M.guards g).image (M.component j),g.2)

theorem tail_guard (g : Guard M.Later) (r u : M.Star) :
    Family.Pure g r u ↔ Plan.Pure (M.guards g,g.2) (M.joined r) (M.joined u) := by
  have old : M.earlySet (M.guards g) = ∅ := by
    ext i
    simp only [mem_early,Finset.notMem_empty,iff_false]
    intro hi
    obtain ⟨j,_,eq⟩ := Finset.mem_image.mp hi
    exact (M.earlier i j).ne eq.symm
  have new : M.lateSet (M.guards g) = g.1 := by
    ext i
    rw [mem_late,guards,Finset.mem_image]
    exact ⟨fun ⟨j,h,e⟩ => (show j = i from Subtype.ext e) ▸ h,
      fun h => ⟨_,h,rfl⟩⟩
  rw [← (M.joined_link u).pure (M.joined_link r),old,new]
  exact ⟨fun h => ⟨⟨Family.base_mono h.sub,fun _ _ e => (Finset.notMem_empty _ e).elim⟩,h⟩,
    fun h => h.2⟩

variable [M.Prepared]

theorem sample_pure (g : Guard M.Later) (r u : M.Star) :
    Family.Pure g r u ↔
      ∀ᶠ j in M.U, Plan.Pure (M.guardAt g j) (M.sample r j) (M.sample u j) := by
  obtain ⟨A,ca,a⟩ := M.sample_rep u
  obtain ⟨B,cb,b⟩ := M.sample_rep r
  have big := M.component_place ((ca.union cb).union (M.guards g).finite_toSet.countable)
  have ok : ∀ᶠ j in M.U, Family.Pure g r u ↔
      Plan.Pure (M.guardAt g j) (M.sample r j) (M.sample u j) := by
    filter_upwards [a,b,big] with j l k c
    exact (M.tail_guard g r u).trans
      ((l.enlarge (subset_union_left.trans subset_union_left) c).protect
        (k.enlarge (subset_union_right.trans subset_union_left) c) subset_union_right g.2)
  refine ⟨fun h => ok.mono fun _ t => t.mp h,fun h => ?_⟩
  obtain ⟨_,v,w⟩ := (ok.and h).exists
  exact v.mpr w

end Hull

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
