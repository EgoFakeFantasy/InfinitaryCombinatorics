import InfinitaryCombinatorics.PCF.CleanAddressLayer

/-!
# One low cap hitting a live layer removes a genuine slot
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
def struckLayers (k : Point δ → Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (R : Set (Point δ)) (i : Point δ) (τ : Cardinal.{u}) (F : Set Cardinal.{u})
    (Z : Set ℕ) (ν : Cardinal.{u}) : Set ℕ :=
  {n | n ∈ Z ∧ ∃ x ∈ cleanLayer k B R i τ F n, (x,n+1) ∈ B ν}

theorem LayerWidth.drop (h : LayerWidth k B R i τ F Z (N+1))
    (hg : StrictMono k) (ν : Cardinal.{u}) :
    LayerWidth k B R i τ (insert ν F) (struckLayers k B R i τ F Z ν) N := by
  rintro n ⟨hn,x,hx,hx'⟩
  obtain ⟨z,hz⟩ := h n hn
  obtain ⟨e,he⟩ := hz x hx
  refine ⟨z ∘ e.succAbove,?_⟩
  intro y hy
  have hm : y ∈ cleanLayer k B R i τ F n :=
    ⟨hy.1,fun _ h' => hy.2.1 _ (mem_insert_of_mem _ h'),hy.2.2⟩
  obtain ⟨d,hd⟩ := hz y hm
  have hne : d ≠ e := by
    rintro rfl
    have hxy : x = y := hg.injective
      ((finStep_strictMono_base _).injective (he.symm.trans hd))
    exact hy.2.1 ν (mem_insert _ _) (hxy ▸ hx')
  obtain ⟨t,ht⟩ := Fin.exists_succAbove_eq hne
  exact ⟨t,(congrArg z ht).trans hd⟩

end InfinitaryCombinatorics.PCF
