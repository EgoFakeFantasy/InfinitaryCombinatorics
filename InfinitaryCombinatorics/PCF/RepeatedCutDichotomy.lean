import InfinitaryCombinatorics.PCF.ReflectedPrefixPass

/-!
# Stationary marked omissions or actual full-prefix recurrence
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν γ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j : Point δ} {C E T R D : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {n d N : ℕ}
  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {s : Point δ → ULift.{u} ℕ → Cardinal.{u}}
  {F : Set Cardinal.{u}} {Z Y : Set ℕ} {L : Ideal (ULift.{u} ℕ)}
  {K : Ideal (Point δ × ℕ)}
  {A X : Set (Point δ)} {W : Ideal (Point δ)} {a : ULift.{u} ℕ → Cardinal.{u}}
  {x : ℕ → Point δ} {z : ℕ → Set ℕ} {q : ℕ → Cardinal.{u}}
  {Y₀ : ℕ → Set (Point δ)} {a₀ : ℕ → Cardinal.{u}} {d₀ : ℕ}
  {H : ℕ → Point δ → Ideal (Point δ)} {c : ℕ → Point δ → Cardinal.{u}}
  {s₀ : ℕ → Point δ} {κ : Cardinal.{u}} {R₀ : Set (Point δ)}
  {J : Point δ → ℕ → Point δ → Ideal (Point δ)}
  {M : Point δ → ℕ} {Z₀ : Point δ → Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {Q S A₁ D₁ E₁ : Set (Point δ)}
  {A₀ : Set (Point δ × ℕ)}
/-- A consequence of failure of the exact club conclusion, not a proof
of that conclusion. On the marked side the marker may come from
either pass. No identification of their generator systems is made. -/
theorem FiniteRowClub.omissions_or_recurrence (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) (hA : IsClub A) :
    ∃ C ⊆ A, ∃ D G P r f, ReceiverData k μ C D G P r f ∧
      ((∃ d, PcfProject.Stationary {l | MarkedTrace k μ G D P r f d l}) ∨
        ∃ E ⊆ D, IsClub E ∧ ∃ Q ⊆ E, IsClub Q ∧ DominantTrace k μ G E Q ∧
          ∃ T V b, RecurrentPrefixTower k μ G E Q T V b) := by
  obtain ⟨C,hC,D,B,P,r,f,h,hh⟩ := hf.omissions_or_tops hm hd hu hk hb hg hc he hw hbad hA
  rcases hh with hm'|⟨E,hE,_,R,hR,hRc,hdm,_⟩
  · exact ⟨C,hC,D,B,P,r,f,h,Or.inl hm'⟩
  have hsub := hR.trans hE
  obtain ⟨D',G,P',r',f',h',htest⟩ := h.second_pass hm hd hu hk hb hg hc hw hsub hRc hdm
  refine ⟨R,(hsub.trans h.sub).trans hC,D',G,P',r',f',h',?_⟩
  by_cases hz : PcfProject.Stationary {l ∈ D' | PersistentOmission k μ G D' l}
  · exact Or.inl (h'.marked hd hu hk hz)
  obtain ⟨E',he',hec,R',hr',hrc,hdom⟩ :=
    hf.dominant_of_nonstationary hm hd hu hk hb hg hc hw h'.club h'.system hz
  obtain ⟨Q,hq,hQ,hq',ht⟩ := hf.reflected_tower hm hd hu hk hb hg hc he hw hbad
    h' htest he' hrc hr' hdom
  exact Or.inr ⟨E',he',hec,Q,hq.trans hr',hQ,hq',ht⟩

end InfinitaryCombinatorics.PCF
