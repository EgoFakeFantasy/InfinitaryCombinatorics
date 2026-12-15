import InfinitaryCombinatorics.PCF.RisingFloorSystems

/-!
# A strict sequence of fixed laws inside any prescribed large set
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {g : Point δ → Point δ} {l : Point δ}

  {a : ℕ → ℕ} {N : ℕ} {Y : Ideal (Point δ)} {M : ℕ → Ideal (Point δ)}
  {b' : ℕ → Cardinal.{u}} {g' : ℕ → ℕ → Point δ} {A' : ℕ → Set (Point δ)}
  {F : Set (Point δ)} {β : Point δ}
  {x : ℕ → Point δ}
structure EscapeLine (k : Point δ → Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (R : Set (Point δ)) (i : Point δ) (τ : Cardinal.{u}) (α : Point δ)
    (V : Point δ → Ideal (Point δ)) (g : Point δ → Point δ)
    (x : ℕ → Point δ) (a : ℕ → ℕ) : Prop where
  index : StrictMono x
  floors : StrictMono a
  advance : ∀ m, horizontalRow k 0 (g (x m)) < k (g (x (m+1)))
  step : ∀ m, FloorDeparture k B R i τ (a m) m α (a (m+1)) (V (x m)) (g (x m))

theorem ExactPanel.line (h : ExactPanel k μ B R i U τ V b)
    (hy : NamedProjection k μ i U τ b g α)
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hc : ContinuousBelow k) (hg : StrictMono k)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hU : CutLaw T i U)
    (ht : TerminalDefect k μ U τ) (hx : AllSlabsLow k B R i τ)
    (hA : U.Eventually A) (hξ : ν < k α) (d : ℕ) :
    ∃ x a, EscapeLine k B R i τ α V g x a ∧ a 0 = d ∧ ν < k (g (x 0)) ∧
      ∀ m, x m ∈ A ∩ (T ∩ Iio i) := by
  classical
  let State := ℕ × Iio (k α) × Iio i
  have aux (m : ℕ) (s : State) : ∃ t : State,
      t.2.2.val ∈ A ∩ (T ∩ Iio i) ∧ s.2.2.val < t.2.2.val ∧
      s.2.1.val < k (g t.2.2.val) ∧ t.2.1.val = horizontalRow k 0 (g t.2.2.val) ∧
      FloorDeparture k B R i τ s.1 m α t.1 (V t.2.2.val) (g t.2.2.val) := by
    have hz := U.eventually_and (U.eventually_and hA hU.sites)
      (U.eventually_and (hU.finalSeg _ s.2.2.property)
        (h.departures hy hu hk hc hg hw hB hU.ultra ht hx s.1 m s.2.1.property))
    by_contra hn
    apply hU.ultra.1.not_eventually_of_forall_not _ hz
    rintro j ⟨hj,hl,hh,w,hw'⟩
    exact hn ⟨⟨w,⟨_,hw'.bounds.1⟩,⟨j,hj.2.2⟩⟩,hj,hl,hh,rfl,hw'⟩
  choose shift hn using aux
  obtain ⟨j,hj⟩ := hU.strict_limit.1
  let s : ℕ → State := Nat.rec ⟨d,⟨ν,hξ⟩,⟨j,hj⟩⟩ shift
  let x (m : ℕ) := (s (m+1)).2.2.val
  let a (m : ℕ) := (s m).1
  have step (m) : FloorDeparture k B R i τ (a m) m α (a (m+1)) (V (x m)) (g (x m)) :=
    (hn m (s m)).2.2.2.2
  refine ⟨x,a,⟨strictMono_nat_of_lt_succ (fun m => (hn (m+1) (s (m+1))).2.1),
    strictMono_nat_of_lt_succ (fun m => (step m).grows),?_,step⟩,
    rfl,(hn 0 (s 0)).2.2.1,fun m => (hn m (s m)).1⟩
  intro m
  exact (hn m (s m)).2.2.2.1.symm.trans_lt (hn (m+1) (s (m+1))).2.2.1

end InfinitaryCombinatorics.PCF
