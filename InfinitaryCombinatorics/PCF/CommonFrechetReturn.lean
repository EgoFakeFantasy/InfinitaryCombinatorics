import InfinitaryCombinatorics.PCF.LockedLanding

/-!
# The return threshold precedes the stationary choice of cut and of every law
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
  {d' : ℕ → Cardinal.{u}} {L' : ℕ → Point δ → Cardinal.{u}}
  {J : Ideal (Point δ)}

theorem FiniteRowClub.stationary_locked (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) (hS : PcfProject.Stationary S) :
    ∃ C G a R T x B R', IsClub C ∧ CutRowData k μ G C ∧
      T ⊆ StrictLimitPoints (S ∩ C) ∧ PcfProject.Stationary T ∧
      PcfProject.Stationary {i ∈ T | Order.IsSuccLimit i ∧
        Order.cof (Iio i) = ℵ₀ ∧ (k i).IsSingular ∧ (k i).ord.cof = ℵ₀ ∧
        ∃ t e q b f c d, horizontalRow k 0 t < μ ∧
          ReturnedCutSpine k μ (S ∩ C) T i t a R e x q B b ∧
          LockedReadings k i t a R' e f x c d} := by
  classical
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  obtain ⟨C,G,a,R,T,x,B,hC,h,hT,hT',hs⟩ :=
    hf.stationary_all_high_return hm hd hu hk hb hg hc he hw hbad hS
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  let P (i : Point δ) (R' : ℕ) := ∃ t e q b f c d, horizontalRow k 0 t < μ ∧
    ReturnedCutSpine k μ (S ∩ C) T i t a R e x q B b ∧
    LockedReadings k i t a R' e f x c d
  let A := {i ∈ T | Order.IsSuccLimit i ∧ Order.cof (Iio i) = ℵ₀ ∧
    (k i).IsSingular ∧ (k i).ord.cof = ℵ₀ ∧ ∃ R', P i R'}
  have hA : PcfProject.Stationary A := by
    refine PcfProject.stationary_mono ?_ hs
    rintro i ⟨hj,hl,hi,hm',hc',t,e,q,b,ht,w⟩
    obtain ⟨R',f,c,d,z⟩ := w.lock h
    exact ⟨hj,hl,hi,hm',hc',R',t,e,q,b,f,c,d,ht,w,z⟩
  choose! g hy using fun i (hi : i ∈ A) => hi.2.2.2.2.2
  obtain ⟨R',Y,hY,hst,heq⟩ := exists_stationary_eqOn_const_of_small_codomain
    (hco.trans_ne hu.ne') hω g hA
  refine ⟨C,G,a,R,T,x,B,R',hC,h,hT,hT',PcfProject.stationary_mono ?_ hst⟩
  intro i hi
  obtain ⟨hj,hl,hi',hm',hc',_⟩ := hY hi
  have hx : P i R' := (show g i = R' from heq hi) ▸ hy _ (hY hi)
  exact ⟨hj,hl,hi',hm',hc',hx⟩

end InfinitaryCombinatorics.PCF
