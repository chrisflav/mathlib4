/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack

/-!
# Base change for pseudofunctors to `Cat`
-/

@[expose] public section

universe v' v u' u

namespace CategoryTheory

open Bicategory Opposite

namespace Pseudofunctor

open LocallyDiscreteOpToCat

variable {C : Type u} [Category.{v} C] {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
  {S X W : C} {f : X ⟶ S} {R : F.obj (.mk (op X)) ⥤ F.obj (.mk (op S))}
  (adj : (F.map f.op.toLoc).toFunctor ⊣ R) {h : W ⟶ S}
  {A : F.obj (.mk (op W))} {M : F.obj (.mk (op X))}

def transpose (φ : A ⟶ (F.map h.op.toLoc).toFunctor.obj (R.obj M))
    ⦃Y : C⦄ (q : Y ⟶ S) (g₁ : Y ⟶ W) (g₂ : Y ⟶ X)
    (h₁ : g₁ ≫ h = q := by cat_disch) (h₂ : g₂ ≫ f = q := by cat_disch) :
    (F.map g₁.op.toLoc).toFunctor.obj A ⟶ (F.map g₂.op.toLoc).toFunctor.obj M :=
  (F.map g₁.op.toLoc).toFunctor.map φ ≫
    (F.mapComp' h.op.toLoc g₁.op.toLoc q.op.toLoc (by grind)).inv.toNatTrans.app _ ≫
    (F.mapComp' f.op.toLoc g₂.op.toLoc q.op.toLoc (by grind)).hom.toNatTrans.app _ ≫
    (F.map g₂.op.toLoc).toFunctor.map (adj.counit.app M)

section

variable (φ : A ⟶ (F.map h.op.toLoc).toFunctor.obj (R.obj M))
  {Y : C} (q : Y ⟶ S) (g₁ : Y ⟶ W) (g₂ : Y ⟶ X) (h₁ : g₁ ≫ h = q) (h₂ : g₂ ≫ f = q)

lemma pullHom_transpose {Y' : C} (g : Y' ⟶ Y) (q' : Y' ⟶ S) (g₁' : Y' ⟶ W) (g₂' : Y' ⟶ X)
    (hq : g ≫ q = q') (hg₁ : g ≫ g₁ = g₁') (hg₂ : g ≫ g₂ = g₂') :
    pullHom (transpose adj φ q g₁ g₂ h₁ h₂) g g₁' g₂' hg₁ hg₂ = transpose adj φ q' g₁' g₂' := by
  simp only [transpose, pullHom, Functor.map_comp, Category.assoc, mapComp'_inv_naturality,
    ← mapComp'_hom_naturality_assoc,
    F.mapComp'₀₁₃_inv_app_assoc h.op.toLoc g₁.op.toLoc g.op.toLoc q.op.toLoc
      g₁'.op.toLoc q'.op.toLoc (by grind) (by grind) (by grind),
    F.mapComp'₀₂₃_inv_comp_mapComp'₀₁₃_hom_app_assoc f.op.toLoc g₂.op.toLoc g.op.toLoc
      q.op.toLoc g₂'.op.toLoc q'.op.toLoc (by grind) (by grind) (by grind)]

@[reassoc]
lemma transpose_comp_map {M' : F.obj (.mk (op X))} (ψ : M ⟶ M') :
    transpose adj (φ ≫ (F.map h.op.toLoc).toFunctor.map (R.map ψ)) q g₁ g₂ h₁ h₂ =
      transpose adj φ q g₁ g₂ h₁ h₂ ≫ (F.map g₂.op.toLoc).toFunctor.map ψ := by
  simp only [transpose, Functor.map_comp, Category.assoc]
  rw [mapComp'_inv_naturality_assoc, mapComp'_hom_naturality_assoc, ← Functor.map_comp,
    ← Functor.map_comp, adj.counit_naturality]

@[reassoc]
lemma transpose_comp {A' : F.obj (.mk (op W))} (ψ : A' ⟶ A) :
    transpose adj (ψ ≫ φ) q g₁ g₂ h₁ h₂ =
      (F.map g₁.op.toLoc).toFunctor.map ψ ≫ transpose adj φ q g₁ g₂ h₁ h₂ := by
  simp [transpose]

lemma transpose_self {A : F.obj (.mk (op X))}
    (φ : A ⟶ (F.map f.op.toLoc).toFunctor.obj (R.obj M)) (g : Y ⟶ X) (hg : g ≫ f = q) :
    transpose adj φ q g g hg hg =
      (F.map g.op.toLoc).toFunctor.map (φ ≫ adj.counit.app M) := by
  simp [transpose]

lemma transpose_map_unit (N : F.obj (.mk (op S))) :
    transpose adj ((F.map h.op.toLoc).toFunctor.map (adj.unit.app N)) q g₁ g₂ h₁ h₂ =
      (F.mapComp' h.op.toLoc g₁.op.toLoc q.op.toLoc (by grind)).inv.toNatTrans.app N ≫
      (F.mapComp' f.op.toLoc g₂.op.toLoc q.op.toLoc (by grind)).hom.toNatTrans.app N := by
  have := adj.left_triangle_components N
  dsimp only [transpose]
  rw [mapComp'_inv_naturality_assoc, mapComp'_hom_naturality_assoc, ← Functor.map_comp]
  simp_all

lemma transpose_map_comp_mapComp'_inv {W' : C} (p : W' ⟶ W) (h' : W' ⟶ S) (hp : p ≫ h = h')
    (g₁' : Y ⟶ W') (hg₁' : g₁' ≫ p = g₁) :
    transpose adj ((F.map p.op.toLoc).toFunctor.map φ ≫
      (F.mapComp' h.op.toLoc p.op.toLoc h'.op.toLoc (by grind)).inv.toNatTrans.app _)
        q g₁' g₂ (by grind) h₂ =
      (F.mapComp' p.op.toLoc g₁'.op.toLoc g₁.op.toLoc (by grind)).inv.toNatTrans.app _ ≫
        transpose adj φ q g₁ g₂ h₁ h₂ := by
  simp only [transpose, Functor.map_comp, Category.assoc,
    F.mapComp'₀₁₃_inv_app_assoc h.op.toLoc p.op.toLoc g₁'.op.toLoc h'.op.toLoc
      g₁.op.toLoc q.op.toLoc (by grind) (by grind) (by grind),
    ← mapComp'_inv_naturality_assoc]
  simp

end

lemma bijective_transpose_iff_isIso {Y : C} (q : Y ⟶ S) (g₁ : Y ⟶ W) (g₂ : Y ⟶ X)
    (h₁ : g₁ ≫ h = q) (h₂ : g₂ ≫ f = q) {R' : F.obj (.mk (op Y)) ⥤ F.obj (.mk (op W))}
    (adj' : (F.map g₁.op.toLoc).toFunctor ⊣ R') :
    (∀ (A : F.obj (.mk (op W))), Function.Bijective
      (fun φ : A ⟶ (F.map h.op.toLoc).toFunctor.obj (R.obj M) ↦
        transpose adj φ q g₁ g₂ h₁ h₂)) ↔
    IsIso (adj'.homEquiv _ _
      (transpose adj (𝟙 ((F.map h.op.toLoc).toFunctor.obj (R.obj M))) q g₁ g₂ h₁ h₂)) := by
  rw [isIso_iff_yoneda_map_bijective]
  refine forall_congr' fun A ↦ ?_
  rw [← (adj'.homEquiv A _).bijective.of_comp_iff']
  congr! with φ
  simp [← Adjunction.homEquiv_naturality_left, ← transpose_comp]

variable (h) in
structure HasBaseChange : Prop where
  bijective_transpose ⦃Y : C⦄ (g₁ : Y ⟶ W) (g₂ : Y ⟶ X) (sq : IsPullback g₁ g₂ h f)
    (A : F.obj (.mk (op W))) (M : F.obj (.mk (op X))) :
    Function.Bijective (fun φ : A ⟶ (F.map h.op.toLoc).toFunctor.obj (R.obj M) ↦
      transpose adj φ (g₁ ≫ h) g₁ g₂ rfl sq.w.symm)

end Pseudofunctor

end CategoryTheory
