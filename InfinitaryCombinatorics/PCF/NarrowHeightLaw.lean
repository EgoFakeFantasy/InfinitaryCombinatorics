import InfinitaryCombinatorics.PCF.SwappedProfile

/-!
# A repeated finite slot for the same original height law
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
/-- Only true cofinalities of actual cut laws count; a generator contact
or a formal label is not an entry. A height can have fewer than N entries. -/
def NarrowAlong (k : Point δ → Cardinal.{u}) (R : Set (Point δ))
    (i : Point δ) (τ : Cardinal.{u}) (L : Ideal (ULift.{u} ℕ)) : Prop :=
  ∃ N : ℕ, L.Eventually fun n =>
    ∃ a : Fin N → Cardinal.{u}, ∀ γ < τ,
      AtTail (pairedRow k (fun _ => n.down)) R i γ → γ ∈ range a

theorem ExactPanel.narrow_slot (h : ExactPanel k μ B R i U τ V b)
    (hs : PureProfile k V s) (hu : U.IsUltrafilterDual)
    (hL : FreeHeights L) (hn : NarrowAlong k R i τ L) :
    ∃ x, U.Eventually fun j => L.Eventually fun n => s j n = s x n := by
  classical
  obtain ⟨M,hm⟩ := hn
  have hex (n : ULift.{u} ℕ) :
      ∃ a : Fin M → Cardinal.{u}, (∃ z : Fin M → Cardinal.{u}, ∀ γ < τ,
      AtTail (pairedRow k (fun _ => n.down)) R i γ → γ ∈ range z) →
      ∀ γ < τ, AtTail (pairedRow k (fun _ => n.down)) R i γ → γ ∈ range a := by
    by_cases hb : ∃ z : Fin M → Cardinal.{u}, ∀ γ < τ,
        AtTail (pairedRow k (fun _ => n.down)) R i γ → γ ∈ range z
    · exact ⟨hb.choose,fun _ => hb.choose_spec⟩
    exact ⟨fun _ => 0,fun h' => (hb h').elim⟩
  choose z hz using hex
  obtain ⟨e,_,he⟩ := hu.exists_eventually_of_finset_cover
    (P := fun e j => L.Eventually fun n => s j n = z n e)
    Finset.univ (U.eventually_mono (h.exits 0) (by
      rintro j ⟨_,_,_,a,ha⟩
      apply hL.ultra.exists_eventually_of_finset_cover
        (P := fun e n => s j n = z n e) Finset.univ
      apply L.eventually_mono (L.eventually_and hm (hL.tail a))
      rintro n ⟨h1,h2⟩
      obtain ⟨_,_,hlt,_,hv⟩ := ha _ h2
      obtain ⟨r,hr⟩ := hz n h1 (s j n) ((unique_tcf _ (hs j n) hv).trans_lt hlt)
        ⟨V j,h.law j,hs j n⟩
      exact ⟨r,Finset.mem_univ _,hr.symm⟩))
  have hx : ∃ x, L.Eventually fun n => s x n = z n e := by
    by_contra h'
    exact hu.1.not_eventually_of_forall_not (fun j hj => h' ⟨j,hj⟩) he
  obtain ⟨x,hx⟩ := hx
  exact ⟨x,U.eventually_mono he fun _ hj =>
    L.eventually_mono (L.eventually_and hj hx) fun _ hv => hv.1.trans hv.2.symm⟩

end InfinitaryCombinatorics.PCF
