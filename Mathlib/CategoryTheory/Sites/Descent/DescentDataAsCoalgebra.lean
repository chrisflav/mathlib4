/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou, Christian Merten
-/
module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Cat
public import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
public import Mathlib.CategoryTheory.Monad.Adjunction
public import Mathlib.CategoryTheory.Sites.Descent.BaseChange
public import Mathlib.CategoryTheory.Sites.Descent.DescentData

/-!
# Descent data as coalgebras

Let `F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Adj Cat` be a pseudofunctor
to the bicategory of adjunctions in `Cat`. In particular,
for any morphism `g : X ⟶ Y` in `C`, we have an
adjunction `(g^*, g_*)` between a pullback functor and a
pushforward functor.

In this file, given a family of morphisms `f i : X i ⟶ S` indexed
by a type `ι` in `C`, we introduce a category `F.DescentDataAsCoalgebra f`
of descent data relative to the morphisms `f i`, where the objects are
described as a family of objects `obj i` over `X i`, and the
morphisms relating them are described as morphisms
`obj i₁ ⟶ (f i₁)^* (f i₂)_* (obj i₂)`, similarly as
Eilenberg-Moore coalgebras. Indeed, when the index type `ι`
contains a unique element, we show that
`F.DescentDataAsCoalgebra (fun (i : ι) ↦ f`
identifies to the category of coalgebras for the comonad attached
to the adjunction `(F.map f.op.toLoc).adj`.

## TODO (@joelriou, @chrisflav)

* Compare `DescentDataAsCoalgebra` with `DescentData` when suitable
  pullbacks exist and certain base change morphisms are isomorphisms
-/

@[expose] public section

universe t v' v u' u

namespace CategoryTheory

open Bicategory Opposite

namespace Pseudofunctor

variable {C : Type u} [Category.{v} C]
  {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Adj Cat.{v', u'}}

variable (F) in
/-- Given a pseudofunctor `F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Adj Cat` and a family
of morphisms `f i : X i ⟶ S` in `C`, this is the category of descent data for `F`
relative to the morphisms `f i` where the objects are defined as coalgebras:
the morphisms relating the various objects `obj i` over `X i` are of the
form `obj i₁ ⟶ (f i₁)^* (f i₂)_* (obj i₂)`. This category can be compared
to the corresponding category `DescentData`,
see `DescentDataAsCoalgebra.toDescentDataFunctor`. -/
structure DescentDataAsCoalgebra
    {ι : Type t} {S : C} {X : ι → C} (f : ∀ i, X i ⟶ S) where
  /-- The objects over `X i` for all `i` -/
  obj (i : ι) : (F.obj (.mk (op (X i)))).obj
  /-- The compatibility morphisms. -/
  hom (i₁ i₂ : ι) : obj i₁ ⟶
    (F.map (f i₁).op.toLoc).l.toFunctor.obj
      ((F.map (f i₂).op.toLoc).r.toFunctor.obj (obj i₂))
  counit (i : ι) : hom i i ≫ (F.map (f i).op.toLoc).adj.counit.toNatTrans.app _ = 𝟙 _ := by
    cat_disch
  coassoc (i₁ i₂ i₃ : ι) :
    hom i₁ i₂ ≫ (F.map (f i₁).op.toLoc).l.toFunctor.map
      ((F.map (f i₂).op.toLoc).r.toFunctor.map (hom i₂ i₃)) =
    hom i₁ i₃ ≫
      (F.map (f i₁).op.toLoc).l.toFunctor.map
        ((F.map (f i₂).op.toLoc).adj.unit.toNatTrans.app _) := by cat_disch

namespace DescentDataAsCoalgebra

attribute [reassoc (attr := simp)] counit coassoc

section

variable {ι : Type t} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}

/-- The type of morphisms in `DescentDataAsCoalgebra`. -/
@[ext]
structure Hom (D₁ D₂ : F.DescentDataAsCoalgebra f) where
  /-- The morphisms between the `obj` fields of descent data. -/
  hom (i : ι) : D₁.obj i ⟶ D₂.obj i
  comm (i₁ i₂ : ι) :
    D₁.hom i₁ i₂ ≫
      (F.map (f i₁).op.toLoc).l.toFunctor.map
        ((F.map (f i₂).op.toLoc).r.toFunctor.map (hom i₂)) =
    hom i₁ ≫ D₂.hom i₁ i₂ := by cat_disch

attribute [reassoc (attr := simp)] Hom.comm

instance : Category (F.DescentDataAsCoalgebra f) where
  Hom := Hom
  id _ := { hom _ := 𝟙 _ }
  comp f g := { hom i := f.hom i ≫ g.hom i }

@[ext]
lemma hom_ext {D₁ D₂ : F.DescentDataAsCoalgebra f} {φ φ' : D₁ ⟶ D₂}
    (h : ∀ i, φ.hom i = φ'.hom i) : φ = φ' :=
  Hom.ext (funext h)

@[simp]
lemma id_hom (D : F.DescentDataAsCoalgebra f) (i : ι) :
    Hom.hom (𝟙 D) i = 𝟙 _ := rfl

@[reassoc, simp]
lemma comp_hom {D₁ D₂ D₃ : F.DescentDataAsCoalgebra f} (φ : D₁ ⟶ D₂) (φ' : D₂ ⟶ D₃) (i : ι) :
    (φ ≫ φ').hom i = φ.hom i ≫ φ'.hom i := rfl

/-- Constructor for isomorphisms in `DescentDataAsCoalgebra`. -/
@[simps]
def isoMk {D₁ D₂ : F.DescentDataAsCoalgebra f} (e : ∀ (i : ι), D₁.obj i ≅ D₂.obj i)
    (comm : ∀ (i₁ i₂ : ι), D₁.hom i₁ i₂ ≫
      (F.map (f i₁).op.toLoc).l.toFunctor.map ((F.map (f i₂).op.toLoc).r.toFunctor.map (e i₂).hom) =
      (e i₁).hom ≫ D₂.hom i₁ i₂ := by cat_disch) :
    D₁ ≅ D₂ where
  hom.hom i := (e i).hom
  hom.comm := comm
  inv.hom i := (e i).inv
  inv.comm i₁ i₂ := by
    rw [← cancel_epi (e i₁).hom, ← reassoc_of% (comm i₁ i₂), ← Functor.map_comp, ← Functor.map_comp]
    simp

end

variable (F) in
/-- When the index type `ι` contains a unique element, the category
`DescentDataAsCoalgebra` identifies to the category of coalgebras
over the comonad corresponding to the adjunction
`(F.map f.op.toLoc).adj`. -/
@[simps! functor_obj_A functor_obj_a functor_map_f inverse_obj_obj inverse_obj_hom
  inverse_map_hom counitIso_hom_app_f counitIso_inv_app_f,
  simps! -isSimp unitIso_hom_app_hom unitIso_inv_app_hom]
def coalgebraEquivalence (ι : Type*) [Unique ι] {X S : C} (f : X ⟶ S) :
    F.DescentDataAsCoalgebra (fun (_ : ι) ↦ f) ≌
    (Adjunction.ofCat (F.map f.op.toLoc).adj).toComonad.Coalgebra where
  functor.obj D :=
    { A := D.obj default
      a := D.hom default default }
  functor.map φ := { f := φ.hom default }
  inverse.obj A :=
    { obj _ := A.A
      hom _ _ := A.a
      counit _ := A.counit
      coassoc _ _ _ := A.coassoc.symm }
  inverse.map φ :=
    { hom i := φ.f
      comm _ _ := φ.h }
  unitIso :=
    NatIso.ofComponents
      (fun D ↦ isoMk (fun i ↦ eqToIso congr(D.obj $(by subsingleton)))
        (fun i₁ i₂ ↦ by
          obtain rfl := Subsingleton.elim i₁ default
          obtain rfl := Subsingleton.elim i₂ default
          simp)) (fun {D₁ D₂} α ↦ by
      ext i
      obtain rfl := Subsingleton.elim i default
      simp)
  counitIso := Iso.refl _

end DescentDataAsCoalgebra

variable (F) in
/-- The functor `(F.obj (.mk (op S))).obj ⥤ F.DescentDataAsCoalgebra f`
when `f i : X i ⟶ S` is a family of morphisms. -/
@[simps, implicit_reducible]
def toDescentDataAsCoalgebra
    {ι : Type t} {S : C} {X : ι → C} (f : ∀ i, X i ⟶ S) :
    (F.obj (.mk (op S))).obj ⥤ F.DescentDataAsCoalgebra f where
  obj M :=
    { obj i := (F.map (f i).op.toLoc).l.toFunctor.obj M
      hom i₁ i₂ :=
        (F.map (f i₁).op.toLoc).l.toFunctor.map
          ((F.map (f i₂).op.toLoc).adj.unit.toNatTrans.app _)
      coassoc i₁ i₂ i₃ := by
        rw [← Functor.map_comp, ← Functor.map_comp, Adj.unit_naturality] }
  map g :=
    { hom i := (F.map (f i).op.toLoc).l.toFunctor.map g
      comm i₁ i₂ := by simp [← Functor.map_comp] }

section

variable (ι : Type*) [Unique ι] {X S : C} (f : X ⟶ S)

/-- When `ι` contains a unique element and `f : X ⟶ S` is a morphism,
the composition of `F.toDescentDataAsCoalgebra (fun (_ : ι) ↦ f)`
and the functor of the equivalence
`DescentDataAsCoalgebra.coalgebraEquivalence F ι f` identifies to
`Comonad.comparison` applied to the adjunction corresponding to
`F.map f.op.toLoc`. -/
@[simps!]
def toDescentDataAsCoalgebraCompCoalgebraEquivalenceFunctorIso
    (ι : Type*) [Unique ι] {X S : C} (f : X ⟶ S) :
    F.toDescentDataAsCoalgebra (fun (_ : ι) ↦ f) ⋙
      (DescentDataAsCoalgebra.coalgebraEquivalence F ι f).functor ≅
    Comonad.comparison (Adjunction.ofCat (F.map f.op.toLoc).adj) :=
  Iso.refl _

lemma isEquivalence_toDescentDataAsCoalgebra_iff_isEquivalence_comonadComparison :
    (F.toDescentDataAsCoalgebra (fun (_ : ι) ↦ f)).IsEquivalence ↔
    (Comonad.comparison (Adjunction.ofCat (F.map f.op.toLoc).adj)).IsEquivalence := by
  rw [← Functor.isEquivalence_iff_of_iso
    (F.toDescentDataAsCoalgebraCompCoalgebraEquivalenceFunctorIso ι f)]
  exact ⟨fun _ ↦ inferInstance, fun _ ↦
    Functor.isEquivalence_of_comp_right _
      ((DescentDataAsCoalgebra.coalgebraEquivalence F ι f).functor)⟩

end

section Comparison

open LocallyDiscreteOpToCat

attribute [local implicit_reducible] Pseudofunctor.comp PrelaxFunctor.comp
  PrelaxFunctorStruct.comp Prefunctor.comp Adj.forget₁

variable {ι : Type t} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}

variable (F) in
@[implicit_reducible]
def pullbackAdj {X S : C} (f : X ⟶ S) :
    ((F.comp Adj.forget₁).map f.op.toLoc).toFunctor ⊣ (F.map f.op.toLoc).r.toFunctor :=
  Adjunction.ofCat (F.map f.op.toLoc).adj

namespace DescentDataAsCoalgebra

lemma counit' (D : F.DescentDataAsCoalgebra f) (i : ι) :
    D.hom i i ≫ (F.pullbackAdj (f i)).counit.app (D.obj i) = 𝟙 (D.obj i) :=
  D.counit i

lemma coassoc' (D : F.DescentDataAsCoalgebra f) (i₁ i₂ i₃ : ι) :
    D.hom i₁ i₂ ≫ ((F.comp Adj.forget₁).map (f i₁).op.toLoc).toFunctor.map
      ((F.map (f i₂).op.toLoc).r.toFunctor.map (D.hom i₂ i₃)) =
    D.hom i₁ i₃ ≫ ((F.comp Adj.forget₁).map (f i₁).op.toLoc).toFunctor.map
      ((F.pullbackAdj (f i₂)).unit.app _) :=
  D.coassoc i₁ i₂ i₃

lemma Hom.comm' {D₁ D₂ : F.DescentDataAsCoalgebra f} (φ : D₁ ⟶ D₂) (i₁ i₂ : ι) :
    D₁.hom i₁ i₂ ≫ ((F.comp Adj.forget₁).map (f i₁).op.toLoc).toFunctor.map
      ((F.map (f i₂).op.toLoc).r.toFunctor.map (φ.hom i₂)) = φ.hom i₁ ≫ D₂.hom i₁ i₂ :=
  φ.comm i₁ i₂

@[simps, implicit_reducible]
def descentData (D : F.DescentDataAsCoalgebra f) : (F.comp Adj.forget₁).DescentData f where
  obj := D.obj
  hom _ q i₁ i₂ f₁ f₂ _ _ := transpose (F.pullbackAdj (f i₂)) (D.hom i₁ i₂) q f₁ f₂
  pullHom_hom _ _ g q q' hq _ _ f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂ :=
    pullHom_transpose _ _ q f₁ f₂ hf₁ hf₂ g q' gf₁ gf₂ hq hgf₁ hgf₂
  hom_self _ q i g hg := by rw [transpose_self _ _ _ _ hg, D.counit', Functor.map_id]
  hom_comp _ q i₁ i₂ i₃ f₁ f₂ f₃ hf₁ hf₂ hf₃ := by
    have h := congr(transpose (F.pullbackAdj (f i₂)) $(D.coassoc' i₁ i₂ i₃) q f₁ f₂ hf₁ hf₂)
    rw [transpose_comp_map, transpose_comp, transpose_map_unit] at h
    simp only [transpose, Category.assoc] at h ⊢
    simp [reassoc_of% h]

variable (F f) in
@[simps, implicit_reducible]
def toDescentDataFunctor : F.DescentDataAsCoalgebra f ⥤ (F.comp Adj.forget₁).DescentData f where
  obj D := D.descentData
  map φ :=
    { hom := φ.hom
      comm _ q i₁ i₂ f₁ f₂ hf₁ hf₂ := by
        rw [descentData_hom, descentData_hom, ← transpose_comp, ← transpose_comp_map, φ.comm'] }

end DescentDataAsCoalgebra

lemma transpose_toDescentDataAsCoalgebra_obj_hom (M : (F.obj (.mk (op S))).obj)
    {Y : C} (q : Y ⟶ S) {i₁ i₂ : ι} (f₁ : Y ⟶ X i₁) (f₂ : Y ⟶ X i₂)
    (hf₁ : f₁ ≫ f i₁ = q) (hf₂ : f₂ ≫ f i₂ = q) :
    transpose (F.pullbackAdj (f i₂)) (((F.toDescentDataAsCoalgebra f).obj M).hom i₁ i₂)
      q f₁ f₂ hf₁ hf₂ =
    (((F.comp Adj.forget₁).toDescentData f).obj M).hom q f₁ f₂ hf₁ hf₂ :=
  transpose_map_unit (F.pullbackAdj (f i₂)) q f₁ f₂ hf₁ hf₂ M

variable (F f) in
def toDescentDataAsCoalgebraCompToDescentDataFunctorIso :
    F.toDescentDataAsCoalgebra f ⋙ DescentDataAsCoalgebra.toDescentDataFunctor F f ≅
      (F.comp Adj.forget₁).toDescentData f :=
  NatIso.ofComponents (fun M ↦ DescentData.isoMk (fun i ↦ Iso.refl _)
    (fun _ q i₁ i₂ f₁ f₂ hf₁ hf₂ ↦ by
      simp [-toDescentDataAsCoalgebra_obj_hom, transpose_toDescentDataAsCoalgebra_obj_hom]))

section

variable [∀ i, Limits.HasPullbacksAlong (f i)]
  (hf : ∀ i₁ i₂, HasBaseChange (F.pullbackAdj (f i₂)) (f i₁))
  (hf' : ∀ i₁ i₂ i₃, HasBaseChange (F.pullbackAdj (f i₃))
    (Limits.pullback.fst (f i₁) (f i₂) ≫ f i₁))

namespace DescentDataAsCoalgebra

section

variable (D : (F.comp Adj.forget₁).DescentData f)

noncomputable def ofDescentDataHom (i₁ i₂ : ι) :
    D.obj i₁ ⟶ ((F.comp Adj.forget₁).map (f i₁).op.toLoc).toFunctor.obj
      ((F.map (f i₂).op.toLoc).r.toFunctor.obj (D.obj i₂)) :=
  ((hf i₁ i₂).bijective_transpose _ _
    (IsPullback.of_hasPullback (f i₁) (f i₂)) _ _).surjective
      (D.hom _ _ _ rfl Limits.pullback.condition.symm) |>.choose

lemma transpose_ofDescentDataHom {i₁ i₂ : ι} {Y : C} (q : Y ⟶ S) (f₁ : Y ⟶ X i₁) (f₂ : Y ⟶ X i₂)
    (hf₁ : f₁ ≫ f i₁ = q) (hf₂ : f₂ ≫ f i₂ = q) :
    transpose (F.pullbackAdj (f i₂)) (ofDescentDataHom hf D i₁ i₂) q f₁ f₂ hf₁ hf₂ =
      D.hom q f₁ f₂ := by
  have h := ((hf i₁ i₂).bijective_transpose _ _
    (IsPullback.of_hasPullback (f i₁) (f i₂)) _ _).surjective
      (D.hom _ _ _ rfl Limits.pullback.condition.symm) |>.choose_spec
  rw [← D.pullHom_hom (Limits.pullback.lift f₁ f₂ (by grind)) _ q (by simp [hf₁]) _ _ rfl
    Limits.pullback.condition.symm f₁ f₂ (by simp) (by simp), ← h]
  exact (pullHom_transpose _ _ _ _ _ _ _ _ _ _ _ (by simp [hf₁]) _ _).symm

lemma transpose_hom_comp_ofDescentDataHom {i₁ i₂ i₃ : ι} {Y Z : C} (q : Y ⟶ S)
    (f₁ : Y ⟶ X i₁) (f₂ : Y ⟶ X i₂) (hf₁ : f₁ ≫ f i₁ = q) (hf₂ : f₂ ≫ f i₂ = q)
    (g : Z ⟶ Y) (f₃ : Z ⟶ X i₃) (hf₃ : f₃ ≫ f i₃ = g ≫ q) :
    transpose (F.pullbackAdj (f i₃)) (D.hom q f₁ f₂ ≫
      ((F.comp Adj.forget₁).map f₂.op.toLoc).toFunctor.map (ofDescentDataHom hf D i₂ i₃) ≫
      ((F.comp Adj.forget₁).mapComp' (f i₂).op.toLoc f₂.op.toLoc q.op.toLoc
        (by grind)).inv.toNatTrans.app _)
      (g ≫ q) g f₃ rfl hf₃ =
    transpose (F.pullbackAdj (f i₃))
      (((F.comp Adj.forget₁).map f₁.op.toLoc).toFunctor.map (ofDescentDataHom hf D i₁ i₃) ≫
      ((F.comp Adj.forget₁).mapComp' (f i₁).op.toLoc f₁.op.toLoc q.op.toLoc
        (by grind)).inv.toNatTrans.app _)
      (g ≫ q) g f₃ rfl hf₃ := by
  rw [transpose_comp,
    transpose_map_comp_mapComp'_inv _ _ _ (g ≫ f₂) _ (by grind) _ _ _ hf₂ _ rfl,
    transpose_map_comp_mapComp'_inv _ _ _ (g ≫ f₁) _ (by grind) _ _ _ hf₁ _ rfl,
    transpose_ofDescentDataHom, transpose_ofDescentDataHom,
    map_eq_pullHom _ g (g ≫ f₁) (g ≫ f₂) rfl rfl,
    D.pullHom_hom g q (g ≫ q) rfl f₁ f₂ hf₁ hf₂ _ _ rfl rfl]
  simp only [Category.assoc, Cat.Hom.hom_inv_id_toNatTrans_app_assoc, D.hom_comp]

lemma ofDescentDataHom_counit (i : ι) :
    ofDescentDataHom hf D i i ≫ (F.pullbackAdj (f i)).counit.app (D.obj i) = 𝟙 (D.obj i) := by
  have h := transpose_ofDescentDataHom hf D (f i) (𝟙 _) (𝟙 _) (by simp) (by simp)
  rw [transpose_self _ _ _ _ (by simp), D.hom_self _ _ (by simp)] at h
  have h' := (F.comp Adj.forget₁).mapId'_hom_naturality (𝟙 (X i)).op.toLoc rfl
    (ofDescentDataHom hf D i i ≫ (F.pullbackAdj (f i)).counit.app _)
  rw [← cancel_epi (((F.comp Adj.forget₁).mapId' (𝟙 (X i)).op.toLoc rfl).hom.toNatTrans.app _),
    ← h', h]
  simp

include hf' in
lemma ofDescentDataHom_coassoc (i₁ i₂ i₃ : ι) :
    ofDescentDataHom hf D i₁ i₂ ≫ ((F.comp Adj.forget₁).map (f i₁).op.toLoc).toFunctor.map
      ((F.map (f i₂).op.toLoc).r.toFunctor.map (ofDescentDataHom hf D i₂ i₃)) =
    ofDescentDataHom hf D i₁ i₃ ≫ ((F.comp Adj.forget₁).map (f i₁).op.toLoc).toFunctor.map
      ((F.pullbackAdj (f i₂)).unit.app _) := by
  apply ((hf i₁ i₂).bijective_transpose _ _
    (IsPullback.of_hasPullback (f i₁) (f i₂)) _ _).injective
  dsimp only
  rw [transpose_comp_map, transpose_comp, transpose_map_unit, transpose_ofDescentDataHom,
    ← cancel_mono (((F.comp Adj.forget₁).mapComp' (f i₂).op.toLoc
      (Limits.pullback.snd (f i₁) (f i₂)).op.toLoc
      (Limits.pullback.fst (f i₁) (f i₂) ≫ f i₁).op.toLoc
      (by rw [Limits.pullback.condition]; grind)).inv.toNatTrans.app _)]
  apply ((hf' i₁ i₂ i₃).bijective_transpose _ _
    (IsPullback.of_hasPullback (Limits.pullback.fst (f i₁) (f i₂) ≫ f i₁) (f i₃)) _ _).injective
  simpa using transpose_hom_comp_ofDescentDataHom hf D _ _ _ rfl
    Limits.pullback.condition.symm _ _ Limits.pullback.condition.symm

@[simps, implicit_reducible]
noncomputable def ofDescentData : F.DescentDataAsCoalgebra f where
  obj := D.obj
  hom := ofDescentDataHom hf D
  counit := ofDescentDataHom_counit hf D
  coassoc := ofDescentDataHom_coassoc hf hf' D

end

lemma ofDescentDataHom_comm {D₁ D₂ : (F.comp Adj.forget₁).DescentData f} (φ : D₁ ⟶ D₂) (i₁ i₂ : ι) :
    ofDescentDataHom hf D₁ i₁ i₂ ≫ ((F.comp Adj.forget₁).map (f i₁).op.toLoc).toFunctor.map
      ((F.map (f i₂).op.toLoc).r.toFunctor.map (φ.hom i₂)) =
    φ.hom i₁ ≫ ofDescentDataHom hf D₂ i₁ i₂ := by
  apply ((hf i₁ i₂).bijective_transpose _ _
    (IsPullback.of_hasPullback (f i₁) (f i₂)) _ _).injective
  dsimp only
  rw [transpose_comp_map, transpose_comp, transpose_ofDescentDataHom, transpose_ofDescentDataHom,
    φ.comm _ _ _ rfl Limits.pullback.condition.symm]

lemma ofDescentDataHom_descentData (D : F.DescentDataAsCoalgebra f) (i₁ i₂ : ι) :
    ofDescentDataHom hf D.descentData i₁ i₂ = D.hom i₁ i₂ :=
  ((hf i₁ i₂).bijective_transpose _ _ (IsPullback.of_hasPullback (f i₁) (f i₂)) _ _).injective
    (transpose_ofDescentDataHom hf D.descentData _ _ _ rfl Limits.pullback.condition.symm)

@[simps, implicit_reducible]
noncomputable def fromDescentDataFunctor :
    (F.comp Adj.forget₁).DescentData f ⥤ F.DescentDataAsCoalgebra f where
  obj D := ofDescentData hf hf' D
  map φ :=
    { hom := φ.hom
      comm := ofDescentDataHom_comm hf φ }

@[simps]
noncomputable def descentDataEquivalence :
    F.DescentDataAsCoalgebra f ≌ (F.comp Adj.forget₁).DescentData f where
  functor := toDescentDataFunctor F f
  inverse := fromDescentDataFunctor hf hf'
  unitIso := NatIso.ofComponents (fun D ↦ isoMk (fun i ↦ Iso.refl _)
    (fun i₁ i₂ ↦ by simp [ofDescentDataHom_descentData]))
  counitIso := NatIso.ofComponents (fun D ↦ DescentData.isoMk (fun i ↦ Iso.refl _)
    (fun _ q i₁ i₂ f₁ f₂ hf₁ hf₂ ↦ by simp [transpose_ofDescentDataHom]))

include hf hf' in
lemma isEquivalence_toDescentDataFunctor : (toDescentDataFunctor F f).IsEquivalence :=
  (descentDataEquivalence hf hf').isEquivalence_functor

end DescentDataAsCoalgebra

include hf hf' in
lemma isEquivalence_toDescentData_iff :
    ((F.comp Adj.forget₁).toDescentData f).IsEquivalence ↔
      (F.toDescentDataAsCoalgebra f).IsEquivalence := by
  have := DescentDataAsCoalgebra.isEquivalence_toDescentDataFunctor hf hf'
  rw [← Functor.isEquivalence_iff_of_iso
    (toDescentDataAsCoalgebraCompToDescentDataFunctorIso F f)]
  exact ⟨fun _ ↦ Functor.isEquivalence_of_comp_right _
    (DescentDataAsCoalgebra.toDescentDataFunctor F f), fun _ ↦ inferInstance⟩

end

lemma isEquivalence_toDescentData_iff_isEquivalence_comonadComparison
    (ι : Type*) [Unique ι] {X S : C} {f : X ⟶ S} [Limits.HasPullbacksAlong f]
    (hf : HasBaseChange (F.pullbackAdj f) f)
    (hf' : HasBaseChange (F.pullbackAdj f) (Limits.pullback.fst f f ≫ f)) :
    ((F.comp Adj.forget₁).toDescentData (fun (_ : ι) ↦ f)).IsEquivalence ↔
      (Comonad.comparison (Adjunction.ofCat (F.map f.op.toLoc).adj)).IsEquivalence := by
  rw [isEquivalence_toDescentData_iff (fun _ _ ↦ hf) (fun _ _ _ ↦ hf'),
    isEquivalence_toDescentDataAsCoalgebra_iff_isEquivalence_comonadComparison]

end Comparison

end Pseudofunctor

end CategoryTheory
