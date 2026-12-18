import RandomDecisions
import BoundQuotient

/-! Internal decision tables for all Baire functions of a genuine generic extension. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomCode
open CantorMass Bounding
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M

section
variable (M : Structure.{u})

set_predicate Stock_d / stock_m (w D V Q) in M :=
  ⟪∀ H, H ∈ Q ↔ decisions_sat_l(w,D,V,H)⟫

set_predicate Reads_d / reads_m (G f H) in M :=
  ⟪∀ p ∈ G, ∀ i v, Bounding.mark_sat_l(H,i,v,p) → entry_sat_l(i,v,f)⟫

end

theoremₛ packed_sub (sq : prod U w w) (rect : prod W U D) (sub : M.MemberSubset B D)
    (pack : Packed_d M w B H) : M.MemberSubset H W := by
  intro t ht
  obtain_dep ⟨a,p,hp,tag,i,hi,v,hv,iv⟩ := pack t ht
  exact (rect t).mpr ⟨a,(sq a).mpr ⟨i,hi,v,hv,iv⟩,p,sub p hp,tag⟩

include Z in
theoremₛ stock (w D V : M.Domain) : ∃ Q, Stock_d M w D V Q := by
  obtainₛ U,sq := ⟪w × w⟫ using pairs
  obtainₛ W,rect := ⟪U × D⟫ using pairs
  obtainₛ Q,cut := ⟪H ∈ 𝒫(W) | decisions_sat_l(w,D,V,H)⟫
  exact ⟨Q,fun H => (cut H).trans ⟨And.right,fun h =>
    ⟨packed_sub Z sq rect (fun _ h => h) h.1,h⟩⟩⟩

/-- Every name has a single-valued reading, selected before the
generic. The statement only requires accuracy where the name really
denotes a function. -/
theoremₛ name_decisions (hw : M.IsOmega w) (O : Cond_order_d M D V D) (b t : M.Domain) :
    ∃ H, Decisions_d M w D V H ∧ ∀ U, Generic_d M D V D U → U b →
      let L := extension_l M zf D V D U
      ∀ (ez : L.Models ZFC) (e : M.Domain → L.Domain),
        (∀ a s, Check_d M b a s → Qval_d M D V D U s (e a)) →
        (∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) → Function.Injective e →
        ∀ f, Qval_d M D V D U t f → L.IsSetFunctionFromTo (pairing ez) f (e w) (e w) →
        ∀ q, U q → ∀ i x, Mark_d M H i x q → Entry_d L (e i) (e x) f := by
  obtain_dep ⟨J,tab,meaning⟩ := Bounding.name_table Z O w b t
  obtain_dep ⟨H,dec,old⟩ := clean Z hw tab
  exact ⟨H,dec,fun U gen ub ez e chk all inj f h fn q uq i x hit =>
    meaning U gen ub ez e chk all inj f h fn q uq i x (old i x q hit)⟩

variable {Ω : M.Domain → Prop}
local_alias "ext" => extension_l M zf D V D Ω

/-- In an arbitrary generic extension, the checked stock reads every
Baire function in that extension. -/
theoremₛ read_all (hw : M.IsOmega w) (O : Cond_order_d M D V D) (stock : Stock_d M w D V Q)
    (gen : Generic_d M D V D Ω) (gb : Ω b)
    (ez : (ext).Models ZFC) (e : M.Domain → (ext).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M D V D Ω s (e a))
    (all : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) (inj : Function.Injective e)
    {G : (ext).Domain} (filter : ∀ y, y ∈ G ↔ ∃ x, Ω x ∧ e x = y)
    {f : (ext).Domain} (fn : (ext).IsSetFunctionFromTo (pairing ez) f (e w) (e w)) :
    ∃ K, K ∈ e Q ∧ Reads_d (ext) G f K := by
  obtain_dep ⟨t,_,val⟩ := value_name_l (M := M) (B := D) (R := V) (z := D) (U := Ω) f
  obtain_dep ⟨H,dec,meaning⟩ := name_decisions Z hw O b t
  refine ⟨e H,(all Q _).mpr ⟨H,(stock H).mpr dec,rfl⟩,?_⟩
  intro y hy i v hit
  obtain ⟨q,uq,rfl⟩ := (filter y).mp hy
  obtain_dep ⟨j,x,jx,rfl,rfl⟩ := mark_pull Z ez e inj all hit
  exact meaning Ω gen gb ez e chk all inj f val fn q uq j x jx

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Readers_d / readers_m (w Q G F) in M using I :=
  ⟪∃ W, Formula.satisfies_isFunctionSpace_iff(W,w,w) ∧
    Formula.satisfies_isFunctionFromTo_iff(F,W,Q) ∧
    ∀ f H, entry_sat_l(f,H,F) → reads_sat_l(G,f,H)⟫

theoremₛ readers {G} (all : ∀ f, M.IsSetFunctionFromTo pairs f w w →
    ∃ H, M.mem H Q ∧ Reads_d M G f H) : ∃ F, Readers_d pairs w Q G F := by
  obtainₛ W,space := ⟪w ⟶ w⟫ using pairs
  let ρ := (Definable.nilEnv w).push G
  let φ : BinarySchema 1 := {
    code := closedₛ reads_m (.bound 2) (.bound 1) .newest }
  have rel f H : φ.denote ρ f H ↔ Reads_d M G f H :=
    readₛ reads_sat_l M Z.1 ((ρ.push f).push H)
      (.bound 2) (.bound 1) .newest
  obtain_dep ⟨F,fn,pick⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := W) (Y := Q) (by
    intro f hf
    obtain_dep ⟨H,hq,h⟩ := all f ((space f).mp hf)
    exact ⟨H,hq,(rel f H).mpr h⟩)
  exact ⟨F,W,space,fn,fun f H fh => (rel f H).mp (pick f H fh)⟩

end RandomCode
end InfinitaryCombinatorics.CountableSupport
