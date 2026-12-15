import SplitHull

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace RowQuotient

open YesMetaZFC.SetTheory.Internal

variable (M : Structure.{u}) in
set_predicate Option_d / option_m (B D V H q j m G r) in M :=
  ⟪r ∈ D ∧ accepted_sat_l(B, V, G, r) ∧ entry_sat_l(r, q, V) ∧ rowHit_sat_l(H, j, m, r)⟫

variable (M : Structure.{u}) in
set_predicate Choices_d / choices_m (B D V H q j ω G Y) in M :=
  ⟪∀ m, m ∈ Y ↔ m ∈ ω ∧ ∃ r, option_sat_l(B, D, V, H, q, j, m, G, r)⟫

variable (M : Structure.{u}) in
set_predicate OptionsKey_d / optionsKey_m (t B D V H q j a) in M :=
  ⟪∃ l r, triple_sat_l(t, l, r, a) ∧ triple_sat_l(l, B, D, V) ∧ triple_sat_l(r, H, q, j)⟫

variable (M : Structure.{u}) in
set_predicate ChooseSet_d / chooseSet_m (t G Y) in M :=
  ⟪∃ B D V H q j ω, optionsKey_sat_l(t, B, D, V, H, q, j, ω) ∧
    choices_sat_l(B, D, V, H, q, j, ω, G, Y)⟫

variable (M : Structure.{u}) in
set_predicate ChooseMark_d / chooseMark_m (t G r) in M :=
  ⟪∃ B D V H q j m, optionsKey_sat_l(t, B, D, V, H, q, j, m) ∧
    option_sat_l(B, D, V, H, q, j, m, G, r)⟫

noncomputable def setSchema : UnarySchema 2 := { code := closedₛ chooseSet_m (.bound 2) (.bound 1) .newest }
noncomputable def markSchema : UnarySchema 2 := { code := closedₛ chooseMark_m (.bound 2) (.bound 1) .newest }

variable {B D V H q j a t ω χ I P N : M.Domain}

theorem options_key {L : Structure.{u}} (e : M.Domain → L.Domain)
    (full : ∀ a w, L.mem w (e a) ↔ ∃ x, M.mem x a ∧ e x = w)
    (hull : Hsub_d pairs ω χ I N) (closed : PairClosed M P)
    (bn : Inside M P N B) (dn : Inside M P N D) (vn : Inside M P N V)
    (hn : Inside M P N H) (qn : Inside M P N q) (jn : Inside M P N j) (an : Inside M P N a) :
    ∃ t, Inside M P N t ∧ OptionsKey_d L (e t) (e B) (e D) (e V) (e H) (e q) (e j) (e a) := by
  obtain_dep ⟨l, hl, cl⟩ := inside_triple Z hull closed bn dn vn
  obtain_dep ⟨r, hr, cr⟩ := inside_triple Z hull closed hn qn jn
  obtain_dep ⟨t, ht, ct⟩ := inside_triple Z hull closed hl hr an
  exact ⟨t, ht, e l, e r, image_triple e full ct, image_triple e full cl, image_triple e full cr⟩

theorem key_coords {b d v h p i w} (x : OptionsKey_d M t B D V H q j a)
    (y : OptionsKey_d M t b d v h p i w) :
    B = b ∧ D = d ∧ V = v ∧ H = h ∧ q = p ∧ j = i ∧ a = w := by
  obtain_dep ⟨l, r, ct, cl, cr⟩ := x
  obtain_dep ⟨s, u, ct', cs, cu⟩ := y
  obtain ⟨rfl, rfl, eq⟩ := triple_inj_l M ct ct'
  obtain ⟨rfl, rfl, rfl⟩ := triple_inj_l M cl cs
  obtain ⟨rfl, rfl, rfl⟩ := triple_inj_l M cr cu
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, eq⟩

theorem set_law (ext : Extensional M) (key : OptionsKey_d M t B D V H q j a) (G Y : M.Domain) :
    setSchema.denote (((Definable.nilEnv G).push t).push G) Y ↔
      Choices_d M B D V H q j a G Y := by
  have law : setSchema.denote (((Definable.nilEnv G).push t).push G) Y ↔ ChooseSet_d M t G Y := by
    unfold setSchema
    exact readₛ chooseSet_sat_l M ext ((((Definable.nilEnv G).push t).push G).push Y)
      (.bound 2) (.bound 1) .newest
  refine law.trans ⟨?_, fun ok => ⟨B, D, V, H, q, j, a, key, ok⟩⟩
  rintro ⟨_, _, _, _, _, _, _, key', ok⟩
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := key_coords key key'
  exact ok

theorem mark_law (ext : Extensional M) (key : OptionsKey_d M t B D V H q j a) (G Y : M.Domain) :
    markSchema.denote (((Definable.nilEnv G).push t).push G) Y ↔
      Option_d M B D V H q j a G Y := by
  have law : markSchema.denote (((Definable.nilEnv G).push t).push G) Y ↔ ChooseMark_d M t G Y := by
    unfold markSchema
    exact readₛ chooseMark_sat_l M ext ((((Definable.nilEnv G).push t).push G).push Y)
      (.bound 2) (.bound 1) .newest
  refine law.trans ⟨?_, fun ok => ⟨B, D, V, H, q, j, a, key, ok⟩⟩
  rintro ⟨_, _, _, _, _, _, _, key', ok⟩
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := key_coords key key'
  exact ok
end RowQuotient

end InfinitaryCombinatorics.CountableSupport
