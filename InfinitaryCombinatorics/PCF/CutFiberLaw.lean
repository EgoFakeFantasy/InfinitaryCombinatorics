import InfinitaryCombinatorics.PCF.CutFiberIdeal

/-!
# The full inner marginal is exactly the localized nonstationary ideal
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

theorem ClubReservoir.law (w : ClubReservoir E P) (hd : δ.IsRegular)
    (hu : ℵ₀ < δ) :
    (cutFiberIdeal P hd hu).fubini CutFiber.law = (pointNS hd hu).localize E := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  have hco := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu
  refine Ideal.ext fun S => ⟨?_,?_⟩
  · rintro ⟨D,hD,h⟩
    change ∃ A, IsClub A ∧ ClubAvoids {j | S j ∧ j ∈ E} A
    rw [← not_stationary_iff_exists_club_avoids]
    intro hs
    have hs' : PcfProject.Stationary ({j | S j ∧ j ∈ E} ∩ D) :=
      stationary_inter_isClub hco hs hD
    obtain ⟨i,⟨U,hU,he⟩,hi⟩ := w.full _ (fun _ h' => h'.1.2) hs' D hD
    have hd' := U.eventually_mono he fun _ hj => hj.2
    have ht := U.eventually_mono he fun _ hj => hj.1.1
    exact h ⟨(i,U),hU⟩ ⟨hi,hd'⟩
      (fun hh => ((w.cut i U hU).ultra.small_iff_not_eventually S).mp hh ht)
  rintro ⟨D,hD,h⟩
  refine ⟨D,hD,?_⟩
  intro x hx hn
  apply hn
  exact x.law.subset_small (x.law.eventually_and hx.2 (x.cut w.toClubPressure).sites)
    fun j hj hh => h j hh.1 ⟨hj,hh.2.1⟩

end InfinitaryCombinatorics.PCF
