#include <ruby.h>

static VALUE internal_module;

static void
ensure_internal(void)
{
    if (NIL_P(internal_module)) {
        VALUE trustmark = rb_const_get(rb_cObject, rb_intern("Trustmark"));
        internal_module = rb_const_get(trustmark, rb_intern("Internal"));
    }
}

static VALUE
names_array(int argc, VALUE *argv)
{
    return rb_ary_new_from_values(argc, argv);
}

static VALUE
hook_visibility(int argc, VALUE *argv, VALUE self)
{
    VALUE result = rb_call_super(argc, argv);
    if (argc > 0) {
        ensure_internal();
        rb_funcall(internal_module, rb_intern("remirror_named"), 2, self, names_array(argc, argv));
    }
    return result;
}

static VALUE
hook_module_function(int argc, VALUE *argv, VALUE self)
{
    VALUE result = rb_call_super(argc, argv);
    if (argc > 0) {
        ensure_internal();
        rb_funcall(internal_module, rb_intern("wrap_named_module_functions"), 2, self, names_array(argc, argv));
    }
    return result;
}

static VALUE
install_visibility_hooks(VALUE self, VALUE mod)
{
    rb_define_private_method(mod, "private", hook_visibility, -1);
    rb_define_private_method(mod, "protected", hook_visibility, -1);
    rb_define_private_method(mod, "public", hook_visibility, -1);
    rb_define_private_method(mod, "module_function", hook_module_function, -1);
    return mod;
}

void
Init_trustmark_native(void)
{
    VALUE native = rb_define_module("TrustmarkNative");
    rb_define_singleton_method(native, "install_visibility_hooks", install_visibility_hooks, 1);
    internal_module = Qnil;
}
