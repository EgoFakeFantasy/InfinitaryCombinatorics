import BoundRows

/-! Choosing the prefix witnesses in the terminal model. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace WeakBounding
open YesMetaZFC.SetTheory.Combinatorics
variable {w X N b B R D V F K H G L p f g k n δ γ α : M.Domain}

variable (M : Structure.{u}) in
private set_predicate Choice_d / choice_m (w X H G F y x) in M :=
  ⟪∀ α k B, kpair_sat_l(y,α,k) → entry_sat_l(α,B,F) → escape_sat_l(w,X,H,G,B,k,x)⟫

/-- One internal selection on the countable product of the cofinal
range and ω. In particular, proper covering can be applied to its range. -/
theoremₛ escape_set (hw : M.IsOmega w) (small : M.CardinalLessOrEqual pairs L w)
    (each : ∀ α, M.mem α L → ∀ k, M.mem k w → ∃ x, M.mem x X ∧
      ∀ B, Entry_d M α B F → Escape_d M w X H G B k x) :
    ∃ Y, M.MemberSubset Y X ∧ M.CardinalLessOrEqual pairs Y w ∧
      ∀ α, M.mem α L → ∀ k, M.mem k w → ∀ B, Entry_d M α B F →
        ∃ x, M.mem x Y ∧ Escape_d M w X H G B k x := by
  obtainₛ A,prod := ⟪L × w⟫ using pairs
  have count := ZF.countable_product_l pairs zf hw small
    (ZF.exists_inclusionInjection zf pairs (fun _ h => h)) prod
  let ρ := (((((Definable.nilEnv w).push w).push X).push H).push G).push F
  let φ : BinarySchema 5 := {
    code := closedₛ choice_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel y x : φ.denote ρ y x ↔ Choice_d M w X H G F y x :=
    readₛ choice_sat_l M Z.1 ((ρ.push y).push x)
      (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨J,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := A) (Y := X) (by
    intro y hy
    obtain_dep ⟨α,hα,k,hk,pr⟩ := (prod y).mp hy
    obtain_dep ⟨x,hx,esc⟩ := each α hα k hk
    refine ⟨x,hx,(rel y x).mpr ?_⟩
    intro β i B other entry
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pr other
    exact esc B entry)
  obtainₛ Y,ran := ⟪ranₛ(J)⟫
  refine ⟨Y,fun x hx => ((ran x).mp hx).elim fun _ e => fn.output_mem_of_pairMember e,
    small_range Z (hw.isOrdinal kp) count fn.1 fn.2.1 ran,?_⟩
  intro α hα k hk B hb
  obtain_dep ⟨y,pr⟩ := (pairs).total α k
  obtain_dep ⟨x,_,yx⟩ := fn.2.2 y ((prod y).mpr ⟨α,hα,k,hk,pr⟩)
  exact ⟨x,(ran x).mpr ⟨y,yx⟩,(rel y x).mp (law y x yx) α k B pr hb⟩

variable {U : M.Domain → Prop}
local_alias "later" => extension_l M zf D V D U

/-- Use the very same table in every prefix. In the final model only
the stage, fixed cutoff, table, row graph and generic are parameters. -/
theoremₛ select (hw : M.IsOmega w)
    (sys : Row_system_d pairs δ F K b) (ord : M.IsOrdinal γ)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U)
    (ez : (later).Models ZFC) (e : M.Domain → (later).Domain)
    (all : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) (inj : Function.Injective e)
    {T : (later).Domain} (filter : ∀ y, y ∈ T ↔ ∃ p, U p ∧ e p = y)
    (nat : (later).IsOmega (e w)) (sub : M.MemberSubset L γ)
    (small : (later).CardinalLessOrEqual (pairing ez) (e L) (e w))
    (family : ∀ g, M.mem g X → M.IsSetFunctionFromTo pairs g w w)
    (prev : ∀ α, M.mem α γ → ∀ B R, Entry_d M α B F → Entry_d M α R K →
      UnboundedAt Z w X b B R (fun p => M.mem p B ∧ U p))
    (table : Witnesses M w X H U) :
    ∃ Y, (later).MemberSubset Y (e X) ∧ (later).CardinalLessOrEqual (pairing ez) Y (e w) ∧
      ∀ α, α ∈ e L → ∀ k, k ∈ e w → ∀ B, Entry_d (later) α B (e F) →
        ∃ x, x ∈ Y ∧ Escape_d (later) (e w) (e X) (e H) T B k x := by
  have mem {x y} : e x ∈ e y ↔ M.mem x y := image_member_l e inj all
  apply escape_set ez nat small
  intro a ha u hu
  obtain ⟨α,hα,rfl⟩ := (all L a).mp ha
  obtain ⟨k,hk,rfl⟩ := (all w u).mp hu
  have lt := sub α hα
  obtain_dep ⟨B,R,hb,hr⟩ := prefix_rows Z sys hd lt
  have row := sys.stages α B R hb hr
  have pre := prefix_generic Z row.order (sys.stages γ D V hd hv).order
    (sys.links α γ B R D V hb hr hd hv (ord.transitive.memberSubset lt)) gen
  obtain_dep ⟨x,hx,esc⟩ := Witnesses.escape_at Z hw row pre family (prev α lt B R hb hr) table hk
  refine ⟨e x,mem.mpr hx,?_⟩
  intro C entry
  obtain_dep ⟨i,c,ic,ia,eq⟩ := image_entry_pull_l kp ez.1 e inj all entry
  have eq' := sys.conditions.2.1.2 α c B (inj ia ▸ ic) hb
  subst c
  subst C
  intro t ht cert le
  obtain ⟨g,hg,rfl⟩ := (all X t).mp ht
  exact esc g hg ((certified_iff Z ez e inj all filter).mp cert)
    ((leStar_iff Z ez e inj all (family x hx) (family g hg)).mp le)

end WeakBounding


end InfinitaryCombinatorics.CountableSupport
