import InfinitaryCombinatorics.PCF.SpectralRelaySystem

/-!
# Failure forces more singletons or a larger joint jump

The second count is restricted to the SAME labels as the first
cohort. No exception is made for infinitely many fixed points.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X Y Z : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {d : Y → Cardinal.{u}} {μ ν θ δ : Cardinal.{u}} {G : X → Set I} {C : Y → Set X}
  {T : Set I} {Λ D : Set Cardinal.{u}}

/-- A second jump on a product of relative singleton traces. Its
count includes only labels first appearing at both specified cuts. -/
def JointTraceJump (a : I → Cardinal.{u}) (μ : Cardinal.{u}) : Prop :=
  ∃ (χ : Cardinal.{u}) (X : Type u) (b : X → Cardinal.{u}),
    μ < χ ∧ χ ∈ FixedFrontier a ∧ #X ≤ μ ∧ Function.Injective b ∧
    range b = {ν | FirstAtom a μ ν} ∧ WideTrace b χ ∧
    (∀ ν, Possible b ν → Possible a ν) ∧
    lift.{u+1} χ < #{ν // FirstTrace a μ ν ∧ FirstTrace b χ ν}

/-- No width restriction on the global spectrum or cut set. -/
theorem spectral_joint_jump
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) (bad : ¬SpectralComplete a) :
    ∃ μ, WideTrace a μ ∧ (lift.{u+1} μ < #{ν // FirstAtom a μ ν} ∨
      JointTraceJump a μ) := by
  classical
  rcases finite_or_infinite I with hf|hinf
  · exact (bad (spectral_complete_finite hr hp)).elim
  have hi := aleph0_le_mk I
  by_contra! hn
  apply bad
  apply spectral_of_first_relays hr hp (fun μ p => (hn μ p).1)
  intro μ w
  obtain ⟨X,b,inj,eq⟩ := possible_list (Λ := {ν | FirstAtom a μ ν}) hr hp
    (fun _ h => h.trace.possible hr)
  have full (x : X) : FirstAtom a μ (b x) := eq.subset (mem_range_self _)
  have cover (ν) (p : FirstAtom a μ ν) : ν ∈ range b := eq.symm.subset p
  have size : #X ≤ μ := by
    apply (lift_le.{u+1,u}).mp
    apply le_trans _ (hn μ w).1
    change lift.{u+1} #X ≤ #↥{ν | FirstAtom a μ ν}
    rw [← eq,← lift_id'.{u,u+1} #(range b),lift_mk_le']
    exact ⟨fun x => ⟨b x,mem_range_self _⟩,
      fun _ _ e => inj (congrArg Subtype.val e)⟩
  have ok (x) := (full x).trace.possible hr
  have rb (x) := (ok x).1
  have prog (x) := size.trans_lt (full x).trace.1
  apply first_relay_of_light hr hp hi inj size full cover
  apply light_book_of_first_parts rb prog
  · intro ν h
    obtain ⟨U,hu,_,ht⟩ := (h.2.1.return_atoms (Λ := {θ | FirstTrace a μ θ})
      h hr hp hi ok cover).onSupport
    exact ⟨(h.possible hr).1,U,hu,ht⟩
  intro χ lim
  by_contra! large
  have steps : WideTrace b χ := ⟨lim,large.trans_le
    (mk_le_mk_of_subset (fun _ t => t.2))⟩
  obtain ⟨x,_,lt⟩ := lim.2 _ lim.1
  exact (hn μ w).2 ⟨χ,X,b,(full x).trace.1.trans lt,steps.frontier ok prog,size,
    inj,eq,steps,fun ν => possible_of_progressive hr hp ok prog,large⟩

end InfinitaryCombinatorics.PCF
