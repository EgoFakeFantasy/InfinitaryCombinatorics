import InfinitaryCombinatorics.PCF.SlotMarginInput

/-!
# A single returned ladder for every slot, with the original inner spine frozen
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {f : ℕ → Point δ} {b : ℕ → Cardinal.{u}} {m n R : ℕ}
  {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {v : Point δ → ℕ → Point δ → Cardinal.{u}} {H : Point δ → Point δ → ℕ}
  {h : Point δ → ℕ}
  {M : Point δ → ℕ}
  {g : Point δ → ℕ}
  {P : Ideal (Point δ × ℕ)}
  {y : ℕ → Point δ → Cardinal.{u}} {A : Point δ → ℕ}
  {V' : Ideal (Point δ × ℕ)}
  {Z : Point δ → ℕ → Point δ → Ordinal.{u}}
  {D : Point δ → Cardinal.{u}} {B : Point δ → ℕ → Cardinal.{u}}
  {R' : ℕ} {T : Set (Point δ)}
  {s : ∀ j, Point (D j) → Section (fun l => finStep (k l) (a+n+1))}
  {Y : Point τ → Section D}
  {F : Point τ → Section (fun l => finStep (k l) (a+n+1))}
  {α : Point τ} {z : Section D} {g' : Point δ → Ordinal.{u}} {r l : ℕ}

/-- The owner ladder e is built by the simultaneous generator
reflection; it is not required to be the originally given ladder x i. -/
structure ReturnedCutSpine (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (S T : Set (Point δ)) (i t : Point δ) (a R : ℕ) (e : ℕ → Point δ)
    (x : Point δ → ℕ → Point δ) (q : Point δ → Point δ)
    (B : Point δ → ℕ → Cardinal.{u}) (b : ℕ → Cardinal.{u}) : Prop extends
    OrderedCutSpine k μ S i a R e x q B where
  returned : ReturnedMargins T B i e
  input : MarginInput T (sourceSchedule k a) B x
  self : SimultaneousFirstBlock k μ S i t a R (x i) (B i) b

theorem ReturnedMargins.spine (h : ReturnedMargins T B i e)
    (hp : MarginInput T (sourceSchedule k a) B x)
    (hi : SimultaneousFirstBlock k μ S i t a R (x i) (B i) b)
    (ht : ∀ j ∈ T, ∃ u d, horizontalRow k 0 u < μ ∧
        SimultaneousFirstBlock k μ S j u a R (x j) (B j) d) :
    ∃ q, ReturnedCutSpine k μ S T i t a R e x q B b := by
  obtain ⟨q,hq,hc⟩ := low_cut_owner (x := x) h.increasing
    (fun m => (Ideal.finiteSet ℕ).eventually_of_forall (hp.below _ (h.sites m).1))
    (fun m => hp.reaches _ (h.sites m).1)
  refine ⟨q,⟨fun m => (h.sites m).2,h.tails,?_,hq,?_⟩,h,hp,hi⟩
  · rintro _ ⟨m,rfl⟩
    obtain ⟨u,d,_,p⟩ := ht _ (h.sites m).1
    exact ⟨u,d,p⟩
  rintro _ ⟨m,rfl⟩
  exact hc m

end InfinitaryCombinatorics.PCF
