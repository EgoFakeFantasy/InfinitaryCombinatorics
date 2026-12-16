import InfinitaryCombinatorics.PCF.ReturnedCutSpine

/-!
# Return on a club within the actual stationary family of inner witnesses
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

theorem choose_return_spine (hd : δ.IsRegular) (h : CutRowData k μ G C)
    (hst : PcfProject.Stationary T)
    (ht : ∀ j ∈ T, ∃ t e c b, horizontalRow k 0 t < μ ∧
      SimultaneousFirstBlock k μ S j t a R e c b) :
    ∃ x B, PcfProject.Stationary {i ∈ T | ∃ t e q b, horizontalRow k 0 t < μ ∧
      ReturnedCutSpine k μ S T i t a R e x q B b} := by
  obtain ⟨x,B,hp,hT⟩ := slot_margin_input hd h ht
  refine ⟨x,B,PcfProject.stationary_mono ?_ (hp.stationary hd h.uncountable hst)⟩
  rintro i ⟨hi,e,h⟩
  obtain ⟨t,b,ht,hi'⟩ := hT i hi
  obtain ⟨q,hq⟩ := h.spine hp hi' hT
  exact ⟨hi,t,e,q,b,ht,hq⟩

end InfinitaryCombinatorics.PCF
