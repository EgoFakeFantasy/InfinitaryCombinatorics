import Formalizations.CHBracket.Occupancy

/-!
# Joint continuity of a varying family of fusion limits

The stage from which a finite fibre is protected can be chosen in
a neighbourhood of the parameter. Each corresponding band is a
compact image. At any point of the closure, compare with the actual
limit by induction over the earlier output coordinates.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

variable {Γ : Type} [LinearOrder Γ] {D : Λ → Type} [∀ i, Inhabited (D i)]
  {E : Γ → Type} [∀ i, Inhabited (E i)] {s t u : WithTop Γ}

variable {I : Type} [LinearOrder I] [Nonempty I]
open Plan
namespace Sequence
variable (F : A Λ → Sequence I E)

def JointBand (A₀ : A Λ → Full E) (i : Γ) (n : ℕ) : Set ((A Λ × A Γ) × A Γ) :=
  {z | ∃ b, (A₀ z.1.1).f b = z.2 ∧ Agree n (z.1.2 i) (b i)}

omit [LinearOrder Λ] in
theorem jointBand_closed {A₀ : A Λ → Full E} (h : Varying A₀) (i : Γ) (n : ℕ) :
    IsClosed (JointBand A₀ i n) := by
  let B : Set ((A Λ × A Γ) × A Γ) := {z | Agree n (z.1.2 i) (z.2 i)}
  have cl : IsClosed B := by
    simp only [B,Agree,ofPred_forall]
    refine isClosed_iInter fun k => isClosed_iInter fun _ => isClosed_eq ?_ ?_
    · exact (continuous_apply k).comp ((continuous_apply i).comp continuous_fst.snd)
    exact (continuous_apply k).comp ((continuous_apply i).comp continuous_snd)
  let f (z : (A Λ × A Γ) × A Γ) := (z.1,(A₀ z.1.1).f z.2)
  have eq : JointBand A₀ i n = f '' B := by
    ext z
    constructor
    · rintro ⟨b,e,k⟩
      exact ⟨(z.1,b),k,Prod.ext rfl e⟩
    rintro ⟨v,e,rfl⟩
    exact ⟨_,rfl,e⟩
  rw [eq]
  exact (cl.isCompact.image (show Continuous f from continuous_fst.prodMk
    (h.co.comp (continuous_fst.fst.prodMk continuous_snd)))).isClosed

def LocalProtection :=
  ∀ (x : A Λ) (i : Γ) (n : ℕ), ∃ j : I, ∀ᶠ y in 𝓝 x, ∀ᶠ k in atTop,
    Pure ({i},n) ((F y).a j) ((F y).a k)

variable [WellFoundedLT Γ]

omit [LinearOrder Λ] in
theorem joint (v : ∀ j, Varying (fun x => (F x).a j)) (h : LocalProtection F) :
    Continuous (fun z : A Λ × A Γ => (F z.1).limit z.2) := by
  apply continuous_of_isClosed_graph
  apply isClosed_iff_frequently.mpr
  rintro ⟨⟨x,y⟩,z⟩ near
  rw [Function.mem_graph]
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    funext n
    obtain ⟨j,u⟩ := h x i (n+1)
    have k : ∀ᶠ b : (A Λ × A Γ) × A Γ in 𝓝 ((x,y),z),
        ∀ᶠ l in atTop, Pure ({i},n+1) ((F b.1.1).a j) ((F b.1.1).a l) :=
      (continuous_fst.fst.tendsto ((x,y),z)).eventually u
    have hit : ((x,y),z) ∈ JointBand (fun a => (F a).a j) i (n+1) := by
      refine isClosed_iff_frequently.mp (jointBand_closed (v j) _ _) _ ?_
      refine (near.and_eventually k).mono fun b t => ?_
      obtain ⟨w,e,g⟩ := (F b.1.1).read_at ((F b.1.1).mem b.1.2) _ _ t.2
      exact ⟨w,e.trans (Function.mem_graph.mp t.1),g⟩
    obtain ⟨w,e,g⟩ := hit
    obtain ⟨a,l,d⟩ := (F x).read_at ((F x).mem y) _ _ u.self_of_nhds
    have hp : Prev i ((F x).limit y) z := ih
    change ((F x).a j).f w = z at e
    rw [← l,← e] at hp
    have value := ((F x).a j).chart.lip (((F x).a j).chart.prev.mp hp) (d.symm.trans g)
    rw [l,e] at value
    exact value n (Nat.lt_succ_self n)

end Sequence

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
