import InfinitaryCombinatorics.PCF.SpectralRelayFrontier

/-!
# Descent along a single incidence graph

The vertices can index the entire spectrum. At each step either a
support already carries a coordinate of the requested value or it
also carries a strictly lower neighbour. There is no depth bound.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
    {R : X → X → Prop} {C : X → Set X} {S T H : Set I} {μ ν θ δ : Cardinal.{u}}

/-- Strict descent on *every* support, with a coordinate as an endpoint. -/
def SpectralRoute (a : I → Cardinal.{u}) (b : X → Cardinal.{u}) (R : X → X → Prop) : Prop :=
  ∀ y S, OnSupport a S (b y) → (∃ i ∈ S, a i = b y) ∨
    ∃ x, R y x ∧ b x < b y ∧ OnSupport a S (b x)

/-- Endpoints of the finite paths from one label. -/
def routeRow (a : I → Cardinal.{u}) (b : X → Cardinal.{u}) (R : X → X → Prop) (y : X) :
    Set I := {i | ∃ x, Relation.ReflTransGen R y x ∧ a i = b x}

/-- The whole reachable row meets every support of its label. -/
theorem SpectralRoute.meets (h : SpectralRoute a b R)
    {y : X} (hy : OnSupport a S (b y)) : ∃ i ∈ S, i ∈ routeRow a b R y := by
  let L := {ν | ∃ x, Relation.ReflTransGen R y x ∧ OnSupport a S (b x) ∧ b x = ν}
  obtain ⟨_,⟨x,p,hx,rfl⟩,low⟩ := Cardinal.lt_wf.has_min L ⟨_,y,.refl,hy,rfl⟩
  obtain ⟨i,q,v⟩ | ⟨z,e,lt,hz⟩ := h x S hx
  · exact ⟨i,q,x,p,v⟩
  exact (low _ ⟨z,.tail p e,hz,rfl⟩ lt).elim

/-- A single paid step at each test. No assumption is made about
whether the next vertex is terminal. -/
def RouteControl (a : I → Cardinal.{u}) (b : X → Cardinal.{u}) (R : X → X → Prop) : Prop :=
  ∀ ν, Possible a ν → ∃ T H, Generates a ν T ∧ UnsplitSpectrum a T ∧
    (belowIdeal a (Order.succ ν)).Small H ∧
    ∀ y x, OnSupport a T (b y) → R y x → OnSupport a (setOf H) (b x)

end InfinitaryCombinatorics.PCF
