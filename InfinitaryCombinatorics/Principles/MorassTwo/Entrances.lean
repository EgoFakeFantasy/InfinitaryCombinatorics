import InfinitaryCombinatorics.Principles.MorassTwo.Stages

/-! # The point action at a positive split

The entrance moves to a different level. Only its labels are fixed.
At the least level there is no restriction on that point action.
-/

noncomputable section
namespace InfinitaryCombinatorics.MorassTwo
universe u
variable {X Y A : Type u} [LinearOrder X] [LinearOrder Y] [LinearOrder A]
variable {M : MorassDiagram X Y} {a b c : X} {i k : A}

def Embedding.FixedEntrance (f : Embedding M a b) (c : X) : Prop :=
  ∀ x < c, ∀ p : Point M, p.level = c → (f.point p).val = p.val

def Stages.FixedEntrances (S : Stages M A) : Prop :=
  ∀ i k, LastBefore i k → ∃ f ∈ S.F i k, ∃ c, f.RightAt c ∧ f.FixedEntrance c

theorem Stages.FixedEntrances.at_right {S : Stages M A} (h : S.FixedEntrances)
    (step : LastBefore i k) {f : Embedding M (S.θ i) (S.θ k)}
    (hf : f ∈ S.F i k) (r : f.RightAt c) : f.FixedEntrance c := by
  obtain ⟨g,hg,d,t,q⟩ := h i k step
  have eq : f = g :=
    (S.successor step).unique_right.unique ⟨hf,c,r⟩ ⟨hg,d,t⟩
  subst g
  exact t.unique r ▸ q

theorem Stages.fixedEntrances_iff (S : Stages M A) :
    S.FixedEntrances ↔ ∀ i k, LastBefore i k →
      ∀ f ∈ S.F i k, ∀ c, f.RightAt c → f.FixedEntrance c := by
  refine ⟨fun h _ _ step _ hf _ r => h.at_right step hf r,?_⟩
  intro h i k step
  obtain ⟨f,⟨hf,c,r⟩,_⟩ := (S.successor step).unique_right
  exact ⟨f,hf,c,r,h i k step f hf c r⟩

end InfinitaryCombinatorics.MorassTwo
