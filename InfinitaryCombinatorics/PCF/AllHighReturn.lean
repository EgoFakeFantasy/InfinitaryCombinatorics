import InfinitaryCombinatorics.PCF.ReturnStationaryCuts

/-!
# Simultaneous true lower bounds on returned original ladders under failure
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

/-- The inner schedules x and B precede the selection of i and e.
In particular, both the terminal and all late positive rows have true
large readings on one flattened law for each outer ultra extension. -/
theorem FiniteRowClub.stationary_all_high_return (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) (hS : PcfProject.Stationary S) :
    ∃ C G a R T x B, IsClub C ∧ CutRowData k μ G C ∧
      T ⊆ StrictLimitPoints (S ∩ C) ∧ PcfProject.Stationary T ∧
      PcfProject.Stationary {i ∈ T | Order.IsSuccLimit i ∧
        Order.cof (Iio i) = ℵ₀ ∧ (k i).IsSingular ∧ (k i).ord.cof = ℵ₀ ∧
        ∃ t e q b, horizontalRow k 0 t < μ ∧
          ReturnedCutSpine k μ (S ∩ C) T i t a R e x q B b} := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  obtain ⟨C,_,_,_,_,_,_,W⟩ := hf.receiver_data hm hd hu hk hb hg hc hw IsClub.univ
  have h := W.cutRowData hm hu hk hb hg hc hw
  have ht := stationary_inter_isClub
    (cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu) hS W.ambient
  obtain ⟨a,R,hR⟩ := hf.stationary_first_block hm hd hu hk hb hg hc he hw hbad ht
  let T := {j ∈ StrictLimitPoints (S ∩ C) | Order.cof (Iio j) = ℵ₀ ∧
    (k j).IsSingular ∧ (k j).ord.cof = ℵ₀ ∧
    ∃ t e c b, horizontalRow k 0 t < μ ∧
      SimultaneousFirstBlock k μ (S ∩ C) j t a R e c b}
  have hs : PcfProject.Stationary T := hR
  obtain ⟨x,B,hv⟩ := choose_return_spine (a := a) (R := R) (S := S ∩ C)
    hd h hs (fun _ hj => hj.2.2.2.2)
  refine ⟨C,_,a,R,T,x,B,W.ambient,h,fun _ h => h.1,hs,PcfProject.stationary_mono ?_ hv⟩
  rintro i ⟨hi,hrest⟩
  exact ⟨hi,isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ _) hi.1),hi.2.1,hi.2.2.1,hi.2.2.2.1,hrest⟩

end InfinitaryCombinatorics.PCF
