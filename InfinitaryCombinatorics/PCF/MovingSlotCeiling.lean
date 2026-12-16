import InfinitaryCombinatorics.PCF.SlotSimultaneous

/-!
# No scheduling choice can evade the successor ceiling on the residual trace
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {x : CutFiber P} {m : CutFiber P → ℕ}
  {D : Set (Point δ)} {p : CutFiber P → ℕ → AddressBook δ}
  {p' : CutFiber (HighContact k E a) → ℕ → AddressBook δ}

  {T S : Set (Point δ)} {j : Point δ} {r b : ℕ} {X : Type u} {L : Ideal X}
  {z : X → Point δ × ℕ} {f : Point δ → ℕ} {ρ : Cardinal.{u}}
  {hd : δ.IsRegular} {hu : ℵ₀ < δ} {u₀ : SlotMenu G μ E a}
  {W : ULift.{u} ℕ → Ideal (CutFiber P)} {J : Ideal (ULift.{u} ℕ)}
  {s : ULift.{u} ℕ}

theorem AboveGlobalOmega.moving_ceiling (p₀ : AboveGlobalOmega k μ E hd hu)
    (h : CutRowData k μ G C) (hc : ∀ ξ < μ, ∃ i, ξ < k i)
    (w : ClubReservoir E P) (q : TracePlateau k μ G E d)
    (hK : K.IsUltrafilterDual) (hk : (cutFiberIdeal P hd hu).Le K)
    (ht : HasTrueCofinality (frame (rowArray k) (K.fubini (selectedRowLaw m))) (length τ)) :
    τ ≤ Order.succ (omegaStep μ) := by
  by_cases hh : ∃ n, K.Eventually (fun x => m x = n)
  · obtain ⟨n,hn⟩ := hh
    obtain ⟨r,_,hr⟩ := w.fixed_band h hd hc hK hk hn
    exact (unique_tcf _ ht hr).trans_le
      ((finStep_lt_omegaStep μ (r+1)).trans (Order.lt_succ _)).le
  have hm (r : ℕ) : K.Eventually (fun x => r ≤ m x) := by
    induction r with
    | zero => exact K.eventually_of_forall fun _ => Nat.zero_le _
    | succ r ih =>
      have hz : K.Small (fun x => m x = r) :=
        (hK.small_iff_not_eventually _).mpr fun hx => hh ⟨r,hx⟩
      exact K.subset_small (K.union_small ih hz) fun x hx => by
        by_cases hl : r ≤ m x
        · exact Or.inr (le_antisymm (Nat.le_of_not_gt hx) hl)
        exact Or.inl hl
  have he := fubini_above hk CutFiber.law
  rw [w.law hd hu] at he
  have hv := hK.fubini (selectedRowLaw m) fun x =>
    (x.cut w.toClubPressure).ultra.pushforward _
  apply h.system.tcf_le_of_mem hv ht
  have hg : K.Eventually (fun x => x.law.Eventually
      (fun j => (j,0) ∈ G (Order.succ (omegaStep μ)))) := he _ (p₀.terminal_hat h hc q)
  have hl : K.Eventually (fun x => x.law.Eventually E) :=
    he _ ⟨_,IsClub.univ,fun _ _ hh => hh.1 hh.2⟩
  refine K.eventually_mono (K.eventually_and (hm d) (K.eventually_and hg hl)) ?_
  intro x hx
  exact x.law.eventually_mono (x.law.eventually_and hx.2.1 hx.2.2)
    fun j hj => h.system.transitive _ _ hj.1 (q.tail _ hj.2 _ hx.1)

theorem AboveGlobalOmega.address_ceiling (p₀ : AboveGlobalOmega k μ E hd hu)
    (h : CutRowData k μ G C) (hc : ∀ ξ < μ, ∃ i, ξ < k i)
    (w : ClubReservoir E P) (q : TracePlateau k μ G E d)
    (t : AddressTable k μ D p) (hD : IsClub D) (m : CutFiber P → ℕ)
    (ht : τ ∈ ReadingSet (addressValue k μ)
      ((cutFiberIdeal P hd hu).pushforward (fun x => p x (m x)))) :
    τ ≤ Order.succ (omegaStep μ) := by
  obtain ⟨L,hL,hk,ht⟩ := ht
  obtain ⟨Q,hQ,hsub,rfl⟩ := projection_lift hL hk
  exact p₀.moving_ceiling h hc w q hQ hsub
    (((t.moving hD w.toClubPressure h hd m).extend hsub).ultra_iff hQ |>.mpr ht)

end InfinitaryCombinatorics.PCF
