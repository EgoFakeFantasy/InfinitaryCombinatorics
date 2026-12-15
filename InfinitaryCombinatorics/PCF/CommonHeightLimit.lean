import InfinitaryCombinatorics.PCF.NarrowHeightLaw

/-!
# Common height trace and the true inner value, not just a bound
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


  {S' : Set ℕ} {N : ℕ} {X' : Ideal (Point δ)} {L : Ideal (ULift.{u} ℕ)}
  {J : Point δ → Ideal (ULift.{u} ℕ)} {H : Point δ → Ideal (Point δ × ℕ)}
  {c : Point δ → Cardinal.{u}} {s : Point δ → ULift.{u} ℕ → Cardinal.{u}}
  {t : ℕ → Fin N → Cardinal.{u}}
theorem JointOrders.common (h : JointOrders k U τ V b s (fun _ => L) c)
    (hs : PureProfile k V s) (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hu : U.IsUltrafilterDual) (hv : ∀ j, (V j).IsUltrafilterDual)
    (hL : FreeHeights L) (ht : τ.IsRegular)
    (he : U.Eventually fun j => L.Eventually fun n => s j n = s i n) :
    U.Eventually fun j => c j = τ := by
  have hi : U.Eventually fun j => c j = c i := by
    apply U.eventually_mono he
    intro j hj
    exact unique_tcf _ (tcf_of_eventual_eq (hs.regular hk hv j)
      (hs.regular hk hv i) hL.ultra.1 (h.regular j) hj (h.pure j)) (h.pure i)
  have hm : #(Point δ) < c i := by
    have hI := hL.left (hv i)
    have hon : OnSupport (rowArray k) univ (c i) := ⟨_,hI,hI.1,h.height i⟩
    obtain ⟨⟨x,_|n⟩,_,hx⟩ := hon.lower (rowArray_regular hk)
    · exact ((hp x).trans ((lt_omegaStep _).trans (Order.lt_succ _))).trans_le hx
    exact ((hp x).trans (lt_finStep_succ _ _)).trans_le hx
  have hh : τ = c i := unique_tcf _
    (tcf_of_eventual_eq h.regular (fun _ => h.regular i) hu.1 ht hi h.profile)
    (constant_tcf (h.regular i) hm hu.1)
  exact U.eventually_mono hi fun _ hj => hj.trans hh.symm

end InfinitaryCombinatorics.PCF
