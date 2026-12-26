import InfinitaryCombinatorics.InnerModel.Lists.Hulls.ThinTables

/-! # The canonical local numbering operation

The domain test uses the cut, not a putative cardinal of the layer. Outside the
cut we return the input unchanged.
按指定截点取最小的局部单射，截点之外返回原值。
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}}


variable {X F G s D p q i j U V H K A B z : M.Domain}
variable {w χ μ β N δ t a b c r d Y T R W E ξ l x y : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

variable {P L g n o m : M.Domain}
variable {G' H' F' R' X' N' U' T' L' c' f h u v : M.Domain}

variable {S O Z' Q R₀ i' J : M.Domain}

variable {γ α η θ τ ρ : M.Domain}

open scoped YesMetaZFC.Tactic.Slim

variable (e : Extensional M) in
set_predicate ThinNumber / thinNumber_m (χ β X L x y) in M using e :=
  ⟪(x ∈ β ∧ y ∈ X ∧ Co_inj0_d(x,χ,y) ∧
    ∀ z ∈ X, rd_entry0_sat_l(z,y,L) → ¬ Co_inj0_d(x,χ,z)) ∨
    (¬ x ∈ β ∧ Formula.satisfies_extensionalEq_iff_eq(y,x))⟫

theoremₛ thinNumber_delta {n} (χ β X L x y : Term n) : (thinNumber_m χ β X L x y).IsDelta0 :=
  .disj (.conj (.mem ..) (.conj (.mem ..) (.conj (co_inj0_delta_l ..)
    (.forallMem _ (.imp (rd_entry0_delta_l ..) (.neg (co_inj0_delta_l ..)))))))
    (.conj (.neg (.mem ..)) (.atom ..))

variable (ord : Ra_ordered_d A X L)
include Z ord

theoremₛ thin_number_unique (first : ThinNumber (M := M) χ β X L x y)
    (second : ThinNumber (M := M) χ β X L x z) : y = z := by
  rcases first with ⟨xb,a⟩ | ⟨xb,rfl⟩ <;> rcases second with ⟨xb',b⟩ | ⟨xb',rfl⟩
  · exact rw_fiber_min_unique_l k (f := fun v t => Co_inj0_d t χ v)
      (x := x) (ord.well_l Z) a b
  · exact (xb' xb).elim
  · exact (xb xb').elim
  · rfl

theoremₛ thin_number_table (loc : Rd_local_d X Y) (ly : Rd_enclosed_d Y L)
    (cy : Rd_enclosed_d Y χ) (by' : Rd_enclosed_d Y β) (num : Ra_local_size_d χ β X) :
    ∃ F, M.mem F Y ∧ Fn0_d X X F ∧ ∀ x y, Rd_entry_d x y F → ThinNumber (M := M) χ β X L x y := by
  let φ : Delta0BinarySchema 4 := {
    code := closedₛ set! (x y χ β X L) ⟪⌜thinNumber_m⌝ₚ(χ,β,X,L,x,y)⟫
    delta0 := deltaₛ thinNumber_delta .. }
  let e : Env M 4 := ⟨Fin.cases χ (Fin.cases β (Fin.cases X (fun _ => L))),fun _ => X⟩
  refine loc.function_l k φ e (by rowₛ [cy,by',loc.self_l k,ly]) (P := ThinNumber (M := M) χ β X L)
    (fun _ _ _ _ => readₛ thinNumber_sat_l k.1 ..) ?_
    (fun _ _ _ _ _ _ c d => thin_number_unique Z ord c d)
  intro x xx
  by_cases xb : M.mem x β
  · let ψ : Delta0BinarySchema 1 := {
      code := closedₛ set! (x y χ) ⟪⌜co_inj0_m⌝ₚ(x,χ,y)⟫
      delta0 := deltaₛ co_inj0_delta_l .. }
    let ρ : Env M 1 := ⟨fun _ => χ,fun _ => X⟩
    have read y : ψ.denote ρ y x ↔ Co_inj0_d x χ y := readₛ co_inj0_sat_l Z.1 ..
    haveₛ⟨f,fx,inj⟩ := num x xb
    haveₛ⟨y,yx,val,first⟩ := rw_fiber_min_exists_l k ψ ρ (ord.well_l Z)
      ⟨f,fx,(read f).mpr inj⟩
    exact ⟨y,yx,.inl ⟨xb,yx,(read y).mp val,fun z zx zy hz =>
      first z zx zy ((read z).mpr hz)⟩⟩
  exact ⟨x,xx,.inr ⟨xb,rfl⟩⟩

theoremₛ thin_number_map (dst : Ra_ordered_d B Y P)
    (m : Ra_fin_map_d k X A Y B j) (cc : Rd_entry_d χ χ j)
    (xy : Rd_entry_d x y j) (uv : Rd_entry_d u v j)
    (segment : M.mem x ξ ↔ M.mem y β)
    (src : ThinNumber (M := M) χ ξ X L x u) : ThinNumber (M := M) χ β Y P y v := by
  rcases src with ⟨xt,_,a,first⟩ | ⟨xt,rfl⟩
  · let φ : Delta0UnarySchema 2 := {
      code := closedₛ set! (f x χ) ⟪⌜co_inj0_m⌝ₚ(x,χ,f)⟫
      delta0 := deltaₛ co_inj0_delta_l .. }
    let e (x : M.Domain) : Env M 2 := ⟨Fin.cases x (fun _ => χ),fun _ => X⟩
    have read f x : φ.denote (e x) f ↔ Co_inj0_d x χ f := readₛ co_inj0_sat_l Z.1 ..
    obtain ⟨b,least⟩ := m.minimum_l Z ord dst φ (e x) (e y) (by rowₛ [xy,cc]) uv
      ((read u x).mpr a) (fun z zx zu h => first z zx zu ((read z x).mp h))
    exact .inl ⟨segment.mp xt,m.inject.1.output_mem_of_pairMember uv,(read v y).mp b,
      fun z zy zv h => least z zy zv ((read z y).mpr h)⟩
  exact .inr ⟨mt segment.mpr xt,m.inject.1.1.2 _ _ _ uv xy⟩

end InfinitaryCombinatorics.DoddJensen.Guessing
